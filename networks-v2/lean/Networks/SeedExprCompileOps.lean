import Networks.SeedExprCompileBounds
import Networks.SeedExprBranch
import Networks.SeedExprDiv

/-! Combining the primitive arithmetic commands with operand cleanup. -/

namespace Networks.SeedExprCompile

open Networks.MatrixCompile (Command)
open Networks.MatrixCompile.Command (Values setReg)

variable {ι κ σ : Type} [DecidableEq κ]

inductive BinOp where
  | add | sub | mul | div | mod

def BinOp.eval : BinOp → ℕ → ℕ → ℕ
  | .add => Nat.add
  | .sub => Nat.sub
  | .mul => Nat.mul
  | .div => Nat.div
  | .mod => Nat.mod

def BinOp.command (op : BinOp) (dst : κ) (work : ℕ → κ) : Command κ σ :=
  match op with
  | .add => .seq (Command.copy (work 0) dst (work 2)) (Command.copy (work 1) dst (work 2))
  | .sub => SeedExprBranch.sub (work 0) (work 1) dst (work 2) (work 3)
  | .mul => Command.multiplyAdd (work 0) (work 1) dst (work 2) (work 3)
  | .div => SeedExprDiv.div (work 0) (work 1) dst (work 2) (work 3) (work 4) (work 5)
  | .mod => SeedExprDiv.mod (work 0) (work 1) dst (work 2) (work 3) (work 4) (work 5)

private theorem exec_add (src : ι → κ) (dst : κ) (work : ℕ → κ) (s : ℕ) (u v : Values κ)
    (h : Ready src dst work s u) (hs : 6 ≤ s) (hDst : v dst = 0)
    (hclean : ∀ i, 2 ≤ i → i < 6 → v (work i) = 0) (M : ℕ)
    (ha : v (work 0) ≤ M) (hb : v (work 1) ≤ M) :
    RunsWithin ((BinOp.add).command dst work : Command κ σ) v
      (setReg v dst (v (work 0) + v (work 1))) (30*(M+1)^2) := by
  have hd (i : ℕ) (hi : i < 6) := h.work_dst i (by omega : i < s)
  have hn (i j : ℕ) (hi : i < 6) (hj : j < 6) (hij : i ≠ j) :=
    h.work_ne (by omega : i < s) (by omega : j < s) hij
  let w := setReg v dst (v (work 0))
  have hr : setReg w dst (w dst + w (work 1)) = setReg v dst (v (work 0) + v (work 1)) := by
    funext j
    by_cases hj : j = dst <;> simp [w, setReg, hj, hd 1 (by decide)]
  have h₀ := Command.exec_copy (ι := σ) (hd 0 (by decide)) (hn 0 2 (by decide) (by decide) (by decide))
    (hd 2 (by decide)).symm v (hclean 2 (by decide) (by decide))
  rw [hDst, Nat.zero_add] at h₀
  have h₁ := Command.exec_copy (ι := σ) (hd 1 (by decide)) (hn 1 2 (by decide) (by decide) (by decide))
    (hd 2 (by decide)).symm w (by simpa [w, hd 2 (by decide)] using hclean 2 (by decide) (by decide))
  have hw1 : w (work 1) = v (work 1) := Command.setReg_other _ (hd 1 (by decide)) _
  rw [hr, hw1] at h₁
  have he := (RunsWithin.of_exec h₀ le_rfl).seq (RunsWithin.of_exec h₁ le_rfl)
  apply he.le
  nlinarith

private theorem exec_primitive (op : BinOp) {src : ι → κ} {dst : κ} {work : ℕ → κ}
    {s : ℕ} {u : Values κ} (h : Ready src dst work s u) (hs : 6 ≤ s) (v : Values κ)
    (hDst : v dst = 0) (hclean : ∀ i, 2 ≤ i → i < 6 → v (work i) = 0)
    (M : ℕ) (ha : v (work 0) ≤ M) (hb : v (work 1) ≤ M) :
    RunsWithin (op.command dst work : Command κ σ) v
      (setReg v dst (op.eval (v (work 0)) (v (work 1)))) (30*(M+1)^2) := by
  have hd (i : ℕ) (hi : i < 6) := h.work_dst i (by omega : i < s)
  have hn (i j : ℕ) (hi : i < 6) (hj : j < 6) (hij : i ≠ j) :=
    h.work_ne (by omega : i < s) (by omega : j < s) hij
  have hd0 : work 0 ≠ dst := hd 0 (by decide)
  have hd1 : work 1 ≠ dst := hd 1 (by decide)
  have hd2 : dst ≠ work 2 := (hd 2 (by decide)).symm
  have hd3 : dst ≠ work 3 := (hd 3 (by decide)).symm
  have h02 : work 0 ≠ work 2 := hn 0 2 (by decide) (by decide) (by decide)
  have h03 : work 0 ≠ work 3 := hn 0 3 (by decide) (by decide) (by decide)
  have h12 : work 1 ≠ work 2 := hn 1 2 (by decide) (by decide) (by decide)
  have h13 : work 1 ≠ work 3 := hn 1 3 (by decide) (by decide) (by decide)
  have h23 : work 2 ≠ work 3 := hn 2 3 (by decide) (by decide) (by decide)
  have hz (i : ℕ) (hi : 2 ≤ i) (hj : i < 6) := hclean i hi hj
  cases op with
  | add => exact exec_add src dst work s u v h hs hDst hclean M ha hb
  | sub =>
    apply RunsWithin.of_exec (SeedExprBranch.exec_sub hd0 h02 h03 hd1 h12 h13 hd2 hd3 h23 v hDst
      (hz 2 (by decide) (by decide)) (hz 3 (by decide) (by decide)))
    nlinarith
  | mul =>
    have he := Command.exec_multiplyAdd (ι := σ) h02 h03 h12 h13 hd1 hd2 hd3 h23 v
      (hz 2 (by decide) (by decide)) (hz 3 (by decide) (by decide))
    rw [hDst, Nat.zero_add] at he
    apply RunsWithin.of_exec he
    calc
      _ ≤ M * (5*M+8) + 3 := Nat.add_le_add_right (Nat.mul_le_mul ha (by omega)) _
      _ ≤ _ := by nlinarith
  | div | mod =>
    have hregs : ([work 0, work 1, dst, work 2, work 3, work 4, work 5] : List κ).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true]
      repeat' apply And.intro
      all_goals first | exact not_false | (apply hn <;> decide) | (apply hd; decide) | (apply Ne.symm; apply hd; decide)
    first | apply SeedExprDiv.exec_div hregs v hDst | apply SeedExprDiv.exec_mod hregs v hDst
    all_goals first | exact hz _ (by decide) (by decide) | exact ha | exact hb

def BinOp.finish (op : BinOp) (dst : κ) (work : ℕ → κ) : Command κ σ :=
  .seq (op.command dst work) (.seq (Command.clear (work 0)) (Command.clear (work 1)))

theorem BinOp.exec_finish (op : BinOp) {src : ι → κ} {dst : κ} {work : ℕ → κ}
    {s : ℕ} {u : Values κ} (h : Ready src dst work s u) (hs : 6 ≤ s)
    (hDst : u dst = 0) (a b A B : ℕ) (ha : a ≤ A) (hb : b ≤ B) :
    RunsWithin (op.finish dst work : Command κ σ)
      (setReg (setReg u (work 0) a) (work 1) b)
      (setReg u dst (op.eval a b)) (binaryTicks A B) := by
  have hd (i : ℕ) (hi : i < 6) := h.work_dst i (by omega : i < s)
  have hn (i j : ℕ) (hi : i < 6) (hj : j < 6) (hij : i ≠ j) :=
    h.work_ne (by omega : i < s) (by omega : j < s) hij
  have h0 : work 0 ≠ dst := hd 0 (by decide)
  have h1 : work 1 ≠ dst := hd 1 (by decide)
  have h01 : work 0 ≠ work 1 := hn 0 1 (by decide) (by decide) (by decide)
  let v := setReg (setReg u (work 0) a) (work 1) b
  have hvd : v dst = 0 := by simp [v, h0.symm, h1.symm, hDst]
  have hv0 : v (work 0) = a := by simp [v, h01]
  have hv1 : v (work 1) = b := by simp [v]
  have hclean (i : ℕ) (hi : 2 ≤ i) (hj : i < 6) : v (work i) = 0 := by
    simp [v, hn i 0 hj (by decide) (by omega), hn i 1 hj (by decide) (by omega),
      h.work_zero i (by omega)]
  have he := exec_primitive (σ := σ) op h hs v hvd hclean (A+B)
    (by rw [hv0]; omega) (by rw [hv1]; omega)
  rw [hv0, hv1] at he
  let w := setReg v dst (op.eval a b)
  let w₀ := setReg w (work 0) 0
  have hw₀ : w (work 0) = a := by simp [w, h0, hv0]
  have hw₁ : w₀ (work 1) = b := by simp [w₀, w, h01.symm, h1, hv1]
  have hfinal : setReg w₀ (work 1) 0 = setReg u dst (op.eval a b) := by
    funext j
    by_cases hj : j = dst
    · subst j
      simp [w₀, w, v, h0.symm, h1.symm]
    · by_cases hj0 : j = work 0
      · subst j
        simp [w₀, h01, h0, h.work_zero 0 (by omega)]
      · by_cases hj1 : j = work 1
        · subst j
          simp [h1, h.work_zero 1 (by omega)]
        · simp [w₀, w, v, hj, hj0, hj1]
  have e0 := Command.exec_clear (ι := σ) (work 0) w
  have e1 := Command.exec_clear (ι := σ) (work 1) w₀
  rw [hw₀] at e0
  rw [hw₁, hfinal] at e1
  have he' := he.seq ((RunsWithin.of_exec e0 le_rfl).seq (RunsWithin.of_exec e1 le_rfl))
  exact he'.le (by unfold binaryTicks; omega)

end Networks.SeedExprCompile
