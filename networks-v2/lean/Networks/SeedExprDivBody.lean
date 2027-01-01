import Networks.MatrixCompileArithmetic

/-! A unary division loop advances one dividend unit per iteration. Its countdown
is zero just before the residue wraps, allowing both output variants to share a body. -/

namespace Networks.SeedExprDiv
open MatrixCompile MatrixCompile.Command MatrixProgram

variable {κ ι : Type} [DecidableEq κ]

def result (rem : Bool) (a b : ℕ) : ℕ := if rem then a % b else a / b

def nextOutput (rem : Bool) (out cool : ℕ) : ℕ :=
  if cool = 0 then (if rem then 0 else out + 1) else (if rem then out + 1 else out)

def nextCool (pred cool : ℕ) : ℕ := if cool = 0 then pred else cool - 1

theorem result_succ (rem : Bool) (n b : ℕ) :
    result rem (n+1) (b+1) = nextOutput rem (result rem n (b+1)) (b - n % (b+1)) ∧
      b - (n+1) % (b+1) = nextCool b (b - n % (b+1)) := by
  have hr := Nat.mod_lt n (show 0 < b+1 by omega)
  have he := Nat.mod_add_div n (b+1)
  have hb : 0 < b+1 := by omega
  by_cases hw : n % (b+1) = b
  · have hcool : b - n % (b+1) = 0 := by omega
    have hn : n+1 = 0 + (b+1)*(n/(b+1)+1) := by
      rw [Nat.zero_add, Nat.mul_add, Nat.mul_one]
      omega
    have hmod : (n+1) % (b+1) = 0 := by rw [hn, Nat.add_mul_mod_self_left, Nat.zero_mod]
    have hdiv : (n+1) / (b+1) = n/(b+1)+1 := by
      rw [hn, Nat.add_mul_div_left _ _ hb, Nat.zero_div, Nat.zero_add]
    cases rem <;> simp [result, nextOutput, nextCool, hcool, hmod, hdiv]
  · have hcool : b - n % (b+1) ≠ 0 := by omega
    have hlt : n % (b+1) + 1 < b+1 := by omega
    have hn : n+1 = (n % (b+1)+1) + (b+1)*(n/(b+1)) := by omega
    have hmod : (n+1) % (b+1) = n % (b+1)+1 := by
      rw [hn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    have hdiv : (n+1) / (b+1) = n/(b+1) := by
      rw [hn, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hlt, Nat.zero_add]
    constructor
    · cases rem <;> simp [result, nextOutput, hcool, hmod, hdiv]
    · simp [nextCool, hcool, hmod]
      omega

theorem setReg_comm_of_ne (v : Values κ) {i j : κ} (h : i ≠ j) (a b : ℕ) :
    setReg (setReg v i a) j b = setReg (setReg v j b) i a := by
  funext k
  by_cases hi : k = i
  · subst k
    simp [h]
  · by_cases hj : k = j
    · subst k
      simp [hi]
    · simp [hi, hj]

theorem increase_eq_setReg (v : Values κ) (i : κ) :
    increase v i = setReg v i (v i+1) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [increase]
  · simp [increase, hj]

theorem decrease_eq_setReg (v : Values κ) (i : κ) :
    decrease v i = setReg v i (v i-1) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [decrease]
  · simp [decrease, hj]

def divBody (rem : Bool) (dst pred cool tmp : κ) : Command κ ι :=
  .testDec cool
    (.seq (if rem then clear dst else .inc dst) (copy pred cool tmp))
    (if rem then .inc dst else .skip)

theorem exec_divBody (rem : Bool) {dst pred cool tmp : κ}
    (hdp : dst ≠ pred) (hdc : dst ≠ cool) (hdt : dst ≠ tmp)
    (hpc : pred ≠ cool) (hpt : pred ≠ tmp) (hct : cool ≠ tmp)
    (v : Values κ) (htmp : v tmp = 0) :
    ∃ t : ℕ, Exec (divBody (ι := ι) rem dst pred cool tmp) v (List.replicate t .idle)
      (setReg (setReg v dst (nextOutput rem (v dst) (v cool))) cool
        (nextCool (v pred) (v cool))) ∧ t ≤ v dst + 5*v pred + 4 := by
  by_cases hz : v cool = 0
  · simp only [nextOutput, nextCool, hz, ite_true]
    let w := setReg v dst (if rem then 0 else v dst+1)
    have hfirst : ∃ t : ℕ, Exec (ι := ι) (if rem then clear dst else .inc dst)
        v (List.replicate t .idle) w ∧ t ≤ v dst+1 := by
      cases rem
      · refine ⟨1, ?_, by omega⟩
        simpa [w, increase_eq_setReg] using (Exec.inc (ι := ι) dst v)
      · exact ⟨v dst+1, exec_clear dst v, le_rfl⟩
    obtain ⟨t, hfirst, ht⟩ := hfirst
    have hcopy := exec_copy (ι := ι) hpc hpt hct w (by simpa [w, hdt.symm] using htmp)
    have hwc : w cool = 0 := by simp [w, hdc.symm, hz]
    have hwp : w pred = v pred := by simp [w, hdp.symm]
    rw [hwc, hwp, Nat.zero_add] at hcopy
    have h := Exec.testZero (b := if rem then .inc dst else .skip) hz (hfirst.seq hcopy)
    rw [← List.replicate_add, ← List.replicate_succ] at h
    exact ⟨t + (5*v pred+2)+1, h, by omega⟩
  · simp only [nextOutput, nextCool, ite_eq_right hz]
    have hp : 0 < v cool := Nat.pos_of_ne_zero hz
    let w := setReg v cool (v cool-1)
    have hdec : decrease v cool = w := decrease_eq_setReg v cool
    cases rem
    · refine ⟨1, ?_, by omega⟩
      simpa [divBody, hdec, w] using
        (Exec.testPos (a := (Command.inc dst).seq (copy pred cool tmp)) hp
          (Exec.skip (ι := ι) (decrease v cool)))
    · refine ⟨2, ?_, by omega⟩
      have hinc : increase w dst = setReg w dst (v dst+1) := by
        rw [increase_eq_setReg]
        rw [show w dst = v dst by simp [w, hdc]]
      have h := Exec.testPos (a := (clear dst).seq (copy pred cool tmp)) hp
        (Exec.inc (ι := ι) dst (decrease v cool))
      rw [hdec, hinc, setReg_comm_of_ne v hdc.symm] at h
      exact h

end Networks.SeedExprDiv
