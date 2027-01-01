import Networks.MatrixCompileArithmetic

/-! Saturating subtraction and conditional selection for the counter compiler. -/

namespace Networks.SeedExprBranch

open Networks.MatrixCompile
open Networks.MatrixProgram (Op)
open Command

variable {κ ι : Type} [DecidableEq κ]

/-- Subtract a preserved counter from the destination, saturating at zero. -/
def subFrom (rhs dst loop scratch : κ) : Command κ ι :=
  forLoop rhs loop scratch (.testDec dst .skip .skip)

/-- Store the difference of two preserved counters in an initially zero destination. -/
def sub (lhs rhs dst loop scratch : κ) : Command κ ι :=
  .seq (copy lhs dst scratch) (subFrom rhs dst loop scratch)

/-- Test a scratch counter, clear it, and execute the selected branch. -/
def ifZero (cond : κ) (onZero onPos : Command κ ι) : Command κ ι :=
  .testDec cond onZero (.seq (clear cond) onPos)

/-- Test a counter and restore its value before executing the selected branch. -/
def guardZero (cond : κ) (onZero onPos : Command κ ι) : Command κ ι :=
  .testDec cond onZero (.seq (.inc cond) onPos)

/-- Copy one of two precomputed answers to an initially zero destination. -/
def select (cond onZero onPos dst scratch : κ) : Command κ ι :=
  guardZero cond (copy onZero dst scratch) (copy onPos dst scratch)

private theorem decrementTape (r : ℕ) :
    loopTape (ι := ι) (fun _ => [.idle]) r = List.replicate (2 * r + 1) .idle := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [loopTape, ih, show 2 * (r + 1) + 1 = (2 * r + 1) + 1 + 1 by omega,
      List.replicate_succ, List.replicate_succ]
    rfl

theorem exec_subFrom {rhs dst loop scratch : κ}
    (hrl : rhs ≠ loop) (hrs : rhs ≠ scratch) (hdl : dst ≠ loop) (hls : loop ≠ scratch)
    (v : Values κ) (hl : v loop = 0) (hs : v scratch = 0) :
    Exec (subFrom (ι := ι) rhs dst loop scratch) v
      (List.replicate (7 * v rhs + 3) .idle) (setReg v dst (v dst - v rhs)) := by
  let V (r : ℕ) := setReg (setReg v dst (v dst - (v rhs - r))) loop r
  have hstart : V (v rhs) = setReg v loop (v rhs) := by simp [V]
  have hend : V 0 = setReg v dst (v dst - v rhs) := by
    have hz : setReg v dst (v dst - v rhs) loop = 0 := by simp [hdl.symm, hl]
    simp only [V, Nat.sub_zero]
    rw [← hz, setReg_value]
  have hV (r : ℕ) (_ : r ≤ v rhs) : V r loop = r := by simp [V]
  have hbody (r : ℕ) (hr : r < v rhs) :
      Exec (.testDec dst .skip .skip : Command κ ι) (decrease (V (r + 1)) loop) [.idle] (V r) := by
    let w := decrease (V (r + 1)) loop
    have hd : w dst = v dst - (v rhs - (r + 1)) := by simp [w, decrease, V, hdl]
    have he : decrease w dst = V r := by
      funext j
      by_cases hj : j = dst
      · subst j
        simp [decrease, hd, V, hdl]
        omega
      · by_cases hloop : j = loop
        · subst j
          simp [w, decrease, V, hj]
        · simp [w, decrease, V, hj, hloop]
    change Exec (.testDec dst .skip .skip) w [.idle] (V r)
    by_cases hz : w dst = 0
    · have hsame : decrease w dst = w := by
        funext j
        by_cases hj : j = dst <;> simp [decrease, hj, hz]
      rw [← he, hsame]
      exact Exec.testZero hz (Exec.skip w)
    · rw [← he]
      exact Exec.testPos (Nat.pos_of_ne_zero hz) (Exec.skip _)
  have he := exec_forLoop hrl hrs hls (.testDec dst .skip .skip : Command κ ι) v hl hs V
    (fun _ => [.idle]) hstart hV hbody
  rw [hend, decrementTape, ← List.replicate_add] at he
  have hlen : 5 * v rhs + 2 + (2 * v rhs + 1) = 7 * v rhs + 3 := by omega
  simpa only [subFrom, hlen] using he

theorem exec_sub {lhs rhs dst loop scratch : κ}
    (hld : lhs ≠ dst) (_hll : lhs ≠ loop) (hls : lhs ≠ scratch)
    (hrd : rhs ≠ dst) (hrl : rhs ≠ loop) (hrs : rhs ≠ scratch)
    (hdl : dst ≠ loop) (hds : dst ≠ scratch) (hcs : loop ≠ scratch)
    (v : Values κ) (hd : v dst = 0) (hl : v loop = 0) (hs : v scratch = 0) :
    Exec (sub (ι := ι) lhs rhs dst loop scratch) v
      (List.replicate (5 * v lhs + 7 * v rhs + 5) .idle) (setReg v dst (v lhs - v rhs)) := by
  let w := setReg v dst (v lhs)
  have hcopy := exec_copy (ι := ι) hld hls hds v hs
  rw [hd, zero_add] at hcopy
  have hwLoop : w loop = 0 := by simp [w, hdl.symm, hl]
  have hwScratch : w scratch = 0 := by simp [w, hds.symm, hs]
  have hsub := exec_subFrom (ι := ι) hrl hrs hdl hcs w hwLoop hwScratch
  have hwRhs : w rhs = v rhs := setReg_other v hrd _
  have hresult : setReg w dst (w dst - w rhs) = setReg v dst (v lhs - v rhs) := by
    funext j
    by_cases hj : j = dst <;> simp [w, hj, hrd]
  rw [hresult, hwRhs] at hsub
  have he := hcopy.seq hsub
  rw [← List.replicate_add] at he
  have hlen : (5 * v lhs + 2) + (7 * v rhs + 3) = 5 * v lhs + 7 * v rhs + 5 := by omega
  simpa only [sub, hlen] using he

/-- The subtraction tape has length at most `12 * (M + 1)` on inputs bounded by `M`. -/
theorem sub_steps_le {a b M : ℕ} (ha : a ≤ M) (hb : b ≤ M) :
    5 * a + 7 * b + 5 ≤ 12 * (M + 1) := by omega

theorem exec_ifZero (cond : κ) (onZero onPos : Command κ ι) (v : Values κ)
    {xs : List (Op ι)} {w : Values κ}
    (h : Exec (if v cond = 0 then onZero else onPos) (setReg v cond 0) xs w) :
    Exec (ifZero cond onZero onPos) v (List.replicate (v cond + 1) .idle ++ xs) w := by
  by_cases hz : v cond = 0
  · have hs : setReg v cond 0 = v := by rw [← hz, setReg_value]
    rw [ite_eq_left hz, hs] at h
    simpa only [ifZero, hz, zero_add, List.replicate_succ, List.replicate_zero,
      List.cons_append, List.nil_append] using
      (Exec.testZero (b := .seq (clear cond) onPos) hz h)
  · rw [ite_eq_right hz] at h
    let u := decrease v cond
    have hlen : u cond + 1 = v cond := by
      simp [u, decrease]
      omega
    have hv : setReg u cond 0 = setReg v cond 0 := by
      funext j
      by_cases hj : j = cond <;> simp [u, decrease, setReg, hj]
    have hclear := exec_clear (ι := ι) cond u
    rw [hlen, hv] at hclear
    have he := Exec.testPos (a := onZero) (Nat.pos_of_ne_zero hz) (hclear.seq h)
    simpa only [ifZero, List.replicate_succ, List.cons_append] using he

theorem exec_guardZero (cond : κ) (onZero onPos : Command κ ι) (v : Values κ)
    {xs : List (Op ι)} {w : Values κ}
    (h : Exec (if v cond = 0 then onZero else onPos) v xs w) :
    Exec (guardZero cond onZero onPos) v
      (List.replicate (if v cond = 0 then 1 else 2) .idle ++ xs) w := by
  by_cases hz : v cond = 0
  · rw [ite_eq_left hz] at h
    simpa [guardZero, hz, List.replicate_succ] using
      (Exec.testZero (b := .seq (.inc cond) onPos) hz h)
  · rw [ite_eq_right hz] at h
    have hv : increase (decrease v cond) cond = v := by
      funext j
      by_cases hj : j = cond
      · subst j
        simp [increase, decrease]
        omega
      · simp [increase, decrease, hj]
    have he := Exec.inc (ι := ι) cond (decrease v cond)
    rw [hv] at he
    simpa [guardZero, hz, List.replicate_succ] using
      (Exec.testPos (a := onZero) (Nat.pos_of_ne_zero hz) (he.seq h))

theorem exec_select {cond onZero onPos dst scratch : κ}
    (hzd : onZero ≠ dst) (hzs : onZero ≠ scratch)
    (hpd : onPos ≠ dst) (hps : onPos ≠ scratch) (hds : dst ≠ scratch)
    (v : Values κ) (hd : v dst = 0) (hs : v scratch = 0) :
    Exec (select (ι := ι) cond onZero onPos dst scratch) v
      (List.replicate (if v cond = 0 then 5 * v onZero + 3 else 5 * v onPos + 4) .idle)
      (setReg v dst (if v cond = 0 then v onZero else v onPos)) := by
  let value := if v cond = 0 then v onZero else v onPos
  have hbranch : Exec (if v cond = 0 then copy (ι := ι) onZero dst scratch else copy onPos dst scratch) v
      (List.replicate (5 * value + 2) .idle) (setReg v dst value) := by
    by_cases hz : v cond = 0
    · simpa only [value, ite_eq_left hz, hd, zero_add] using exec_copy (ι := ι) hzd hzs hds v hs
    · simpa only [value, ite_eq_right hz, hd, zero_add] using exec_copy (ι := ι) hpd hps hds v hs
  have he := exec_guardZero cond (copy onZero dst scratch) (copy onPos dst scratch) v hbranch
  rw [← List.replicate_add] at he
  have hlen : (if v cond = 0 then 1 else 2) + (5 * value + 2) =
      if v cond = 0 then 5 * v onZero + 3 else 5 * v onPos + 4 := by
    by_cases hz : v cond = 0 <;> simp [value, hz] <;> omega
  simpa only [select, hlen, value] using he

/-- The selection tape has length at most `5 * (M + 1)` on inputs bounded by `M`. -/
theorem select_steps_le {c a b M : ℕ} (ha : a ≤ M) (hb : b ≤ M) :
    (if c = 0 then 5 * a + 3 else 5 * b + 4) ≤ 5 * (M + 1) := by
  by_cases hz : c = 0 <;> simp [hz] <;> omega

end Networks.SeedExprBranch
