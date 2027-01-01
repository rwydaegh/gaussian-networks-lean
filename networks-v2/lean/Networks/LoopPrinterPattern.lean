import Networks.MatrixCompileSeedRow
import Networks.SeedRowsSyntax

/-! A fixed counter command for the product and three commutators of one candidate.
Its four address registers hold the three sign slots and the activation wire. -/

namespace Networks.LoopPrinter

open MatrixCompile MatrixCompile.Command SeedRows
open MatrixProgram (Op)
open MatrixPrinted (Symbol)

variable {κ : Type}

/-- Form the pattern once with one wire and three distinct sign variables. -/
private def template (neg : Bool) (t : Fin 4) : SignedRow (Slots 0 1 3) :=
  signRow 0 (⟨0, 1, 2, neg, 0⟩ : Candidate 1 3) t

/-- The extra slot is unused, so its choice of address is immaterial. -/
private def names (A B C O : κ) : Slots 0 1 3 → κ := ![O, A, B, C, O]

private def replaceNames {α β : Type} (f : α → β) (p : SignedRow α) : SignedRow β :=
  p.map fun u => (u.1, u.2.map f)

private theorem template_exact (m : ℕ) {w l : ℕ} (r : Candidate w l) (t : Fin 4) :
    replaceNames (names (signSlot m w r.i) (signSlot m w r.j) (signSlot m w r.k)
      (wireSlot m l r.out)) (template r.negative t) = signRow m r t := by
  rcases r with ⟨i, j, k, b, out⟩
  cases b <;> fin_cases t <;> rfl

private theorem rendered_replace {α : Type} {L : ℕ} (d k : ℕ) (v : Values κ)
    (regs : α → κ) (addr : α → Fin L) (hv : ∀ i, v (regs i) = (addr i).val)
    (p : SignedRow α) :
    SeedRow.rendered d k v (replaceNames regs p) =
      MatrixRender.seedRow (replaceNames addr p) := by
  simp [SeedRow.rendered, replaceNames, MatrixRender.seedRow, List.flatMap_map, hv,
    Function.comp_def]

private def emitSign (d k : ℕ) (A B C O loop scratch : κ) (neg : Bool) (t : Fin 4) :
    Command κ (Symbol d k) :=
  SeedRow.emit d k loop scratch (replaceNames (names A B C O) (template neg t))

/-- The four rows are emitted in the same order as the candidate compiler. -/
def signProgram (d k : ℕ) (A B C O loop scratch : κ) (neg : Bool) : Command κ (Symbol d k) :=
  (List.finRange 4).foldr (fun t rest => .seq (emitSign d k A B C O loop scratch neg t) rest)
    .skip

variable [DecidableEq κ]

private theorem exec_emitSign (d k : ℕ) (A B C O loop scratch : κ) (v : Values κ)
    (m : ℕ) {w l : ℕ} (r : Candidate w l) (t : Fin 4)
    (hA : v A = m + w + r.i.val) (hB : v B = m + w + r.j.val)
    (hC : v C = m + w + r.k.val) (hO : v O = m + r.out.val)
    (hl : v loop = 0) (hs : v scratch = 0) (hls : loop ≠ scratch)
    (hdisj : ∀ i ∈ [A, B, C, O], i ≠ loop ∧ i ≠ scratch) :
    ∃ xs, Exec (emitSign d k A B C O loop scratch r.negative t) v xs v ∧
      xs.filter Op.active = rowCode (MatrixRender.seedRow (signRow m r t)) ∧
      xs.length ≤ 25000 * (m + w + l + 1) := by
  let regs := names A B C O
  let addr := names (signSlot m w r.i) (signSlot m w r.j) (signSlot m w r.k) (wireSlot m l r.out)
  have hv : ∀ i, v (regs i) = (addr i).val := by
    intro i
    fin_cases i <;> first | exact hA | exact hB | exact hC | exact hO
  have hmem : ∀ i, regs i ∈ [A, B, C, O] := by
    intro i
    fin_cases i <;> simp [regs, names]
  let p := replaceNames regs (template r.negative t)
  have hbound : Polynomial.Bounded (template r.negative t) 18 3 :=
    signRow_bounded 0 (⟨0, 1, 2, r.negative, 0⟩ : Candidate 1 3) t
  have hlen : p.length ≤ 18 := by
    simpa only [p, replaceNames, List.length_map] using hbound.1
  have hdeg : ∀ u ∈ p, u.2.length ≤ 3 := by
    intro u hu
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hu
    simpa only [List.length_map] using hbound.2 z hz
  have haddr : ∀ u ∈ p, ∀ i ∈ u.2, i ≠ loop ∧ i ≠ scratch ∧ v i ≤ m + w + l + 1 := by
    intro u hu i hi
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hu
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
    exact ⟨(hdisj _ (hmem j)).1, (hdisj _ (hmem j)).2,
      (hv j).trans_le (addr j).isLt.le⟩
  obtain ⟨xs, he, hf, hb⟩ :=
    SeedRow.exec_emit d k hls v hl hs p (m + w + l + 1) 3 haddr hdeg
  refine ⟨xs, he, ?_, ?_⟩
  · have hrow : SeedRow.rendered d k v p = MatrixRender.seedRow (signRow m r t) := by
      exact (rendered_replace d k v regs addr hv _).trans
        (congrArg MatrixRender.seedRow (template_exact m r t))
    rwa [hrow] at hf
  · exact hb.trans ((Nat.add_le_add_right (Nat.mul_le_mul_right _ hlen) 1).trans (by omega))

private theorem exec_sequence {σ α : Type} (cmd : α → Command κ σ) (v : Values κ)
    (row : α → SignedRow σ) (B : ℕ)
    (h : ∀ a, ∃ xs, Exec (cmd a) v xs v ∧ xs.filter Op.active = rowCode (row a) ∧
      xs.length ≤ B) (ts : List α) :
    ∃ xs, Exec (ts.foldr (fun t rest => .seq (cmd t) rest) .skip) v xs v ∧
      xs.filter Op.active = rowCodes (ts.map row) ∧ xs.length ≤ ts.length * B := by
  induction ts with
  | nil => exact ⟨[], Exec.skip _, rfl, by simp⟩
  | cons t ts ih =>
    obtain ⟨xs, hx, hfx, hbx⟩ := h t
    obtain ⟨ys, hy, hfy, hby⟩ := ih
    refine ⟨xs ++ ys, hx.seq hy, ?_, ?_⟩
    · rw [List.filter_append, hfx, hfy]
      rfl
    · rw [List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
      exact Nat.add_le_add hby hbx

/-- Print the four signed tests and preserve all registers, with a linear bound in the
total number of slots. Coincident sign addresses are allowed. -/
theorem exec_signProgram (d k : ℕ) (A B C O loop scratch : κ) (neg : Bool)
    (v : Values κ) (m : ℕ) {w l : ℕ} (r : Candidate w l) (hneg : r.negative = neg)
    (hA : v A = m + w + r.i.val) (hB : v B = m + w + r.j.val)
    (hC : v C = m + w + r.k.val) (hO : v O = m + r.out.val)
    (hl : v loop = 0) (hs : v scratch = 0) (hls : loop ≠ scratch)
    (hdisj : ∀ i ∈ [A, B, C, O], i ≠ loop ∧ i ≠ scratch) :
    ∃ xs, Exec (signProgram d k A B C O loop scratch neg) v xs v ∧
      xs.filter Op.active =
        rowCodes (((List.finRange 4).map (signRow m r)).map (MatrixRender.seedRow (d:=d) (k:=k))) ∧
      xs.length ≤ 100000 * (m + w + l + 1) := by
  subst neg
  obtain ⟨xs, he, hf, hb⟩ := exec_sequence (emitSign d k A B C O loop scratch r.negative)
    v (MatrixRender.seedRow ∘ signRow m r) (25000 * (m + w + l + 1))
    (fun t => exec_emitSign d k A B C O loop scratch v m r t hA hB hC hO hl hs hls hdisj)
    (List.finRange 4)
  refine ⟨xs, he, by rwa [List.map_map], ?_⟩
  rw [List.length_finRange, ← Nat.mul_assoc] at hb
  exact hb

end Networks.LoopPrinter

#print axioms Networks.LoopPrinter.exec_signProgram
