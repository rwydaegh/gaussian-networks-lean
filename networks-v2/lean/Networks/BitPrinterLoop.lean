import Networks.BitPrinterBase

/-! Composition and polynomial bounds for register-preserving printers. -/

namespace Networks.BitPrinter

open MatrixCompile MatrixCompile.Command MatrixProgram

variable {X Y κ ι : Type} [DecidableEq κ]

/-- At each level the printer can read a parameter encoded in its input
registers. The constant in the running time is independent of that parameter. -/
def Prints (P : ℕ → X → Values κ → Prop) (e : ℕ) (c : Command κ ι)
    (out : ℕ → X → List (SignedRow ι)) : Prop :=
  ∃ C : ℕ, ∀ n x v, P n x v → ∃ xs, Exec c v xs v ∧
    xs.filter Op.active = rowCodes (out n x) ∧ xs.length ≤ C * (n+2)^e

variable {P : ℕ → X → Values κ → Prop} {e : ℕ} {a b : Command κ ι}
    {f g : ℕ → X → List (SignedRow ι)}

theorem Prints.weaken {e' : ℕ} (h : Prints P e a f) (he : e ≤ e') :
    Prints P e' a f := by
  obtain ⟨C,h⟩ := h
  refine ⟨C, fun n x v hv => ?_⟩
  obtain ⟨xs,hx,ht,hb⟩ := h n x v hv
  exact ⟨xs,hx,ht,hb.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by omega) he))⟩

theorem Prints.seq (ha : Prints P e a f) (hb : Prints P e b g) :
    Prints P e (.seq a b) (fun n x => f n x ++ g n x) := by
  obtain ⟨A,ha⟩ := ha
  obtain ⟨B,hb⟩ := hb
  refine ⟨A+B, fun n x v hv => ?_⟩
  obtain ⟨xs,hx,ht,hxl⟩ := ha n x v hv
  obtain ⟨ys,hy,hu,hyl⟩ := hb n x v hv
  refine ⟨xs ++ ys,hx.seq hy,?_,?_⟩
  · rw [List.filter_append,ht,hu]
    simp only [rowCodes, List.flatMap_append]
  · rw [List.length_append, Nat.add_mul]
    exact Nat.add_le_add hxl hyl

/-- Unroll a finite loop at compile time. -/
def batch (body : Y → Command κ ι) : List Y → Command κ ι
  | [] => .skip
  | y :: ys => .seq (body y) (batch body ys)

theorem prints_batch {body : Y → Command κ ι} {out : Y → ℕ → X → List (SignedRow ι)}
    (ys : List Y) (h : ∀ y, Prints P e (body y) (out y)) :
    Prints P e (batch body ys) (fun n x => ys.flatMap (fun y => out y n x)) := by
  induction ys with
  | nil => exact ⟨0, fun _ _ v _ => ⟨[], Exec.skip v, rfl, Nat.zero_le _⟩⟩
  | cons y ys ih => exact (h y).seq ih

private theorem loop_bound (C n e : ℕ) :
    (n+1)*(C*(n+2)^e + 8)+4 ≤ (C+12)*(n+2)^(e+1) := by
  have one : 1 ≤ (n+2)^e := Nat.one_le_pow _ _ (by omega)
  calc
    _ ≤ (n+2)*(C*(n+2)^e + 8*(n+2)^e)+4*((n+2)^e*(n+2)) := by
      exact Nat.add_le_add
        (Nat.mul_le_mul (by omega) (Nat.add_le_add_left (by omega) _))
        (Nat.le_mul_of_pos_right _ (by positivity))
    _ = _ := by rw [pow_succ]; ring

/-- Iterate over one more level parameter. Each iteration sees the current
index and preserves the remaining loop count. -/
theorem prints_indices {Q : ℕ → X × ℕ → Values κ → Prop}
    {out : ℕ → X × ℕ → List (SignedRow ι)}
    {count remaining index scratch : κ}
    (hcr : count ≠ remaining) (hcs : count ≠ scratch) (hrs : remaining ≠ scratch)
    (hir : index ≠ remaining)
    (hstart : ∀ n x v, P n x v →
      v count = n+1 ∧ v remaining = 0 ∧ v index = 0 ∧ v scratch = 0)
    (hnext : ∀ n x v, P n x v → ∀ i ≤ n,
      Q n (x,i) (setReg (setReg v index i) remaining (n+1-(i+1))))
    (h : Prints Q e a out) :
    Prints P (e+1) (forIndices count remaining index scratch a)
      (fun n x => (List.range (n+1)).flatMap fun i => out n (x,i)) := by
  obtain ⟨C,h⟩ := h
  refine ⟨C+12, fun n x v hv => ?_⟩
  obtain ⟨hc,hr,hi,hs⟩ := hstart n x v hv
  have he := exec_forIndices hcr hcs hrs hir a v hr hi hs
    (fun i => rowCodes (out n (x,i))) (C*(n+2)^e)
  rw [hc] at he
  obtain ⟨xs,hx,ht,hl⟩ := he (fun i hi => h n (x,i) _ (hnext n x v hv i (by omega)))
  refine ⟨xs,hx,?_,hl.trans (loop_bound C n e)⟩
  simpa only [rowCodes, List.flatMap_assoc] using ht

end Networks.BitPrinter
