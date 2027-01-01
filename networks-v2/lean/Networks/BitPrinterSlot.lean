import Networks.BitPrinterBase

/-! A counter macro for the affine slot index of a bit test. -/

namespace Networks.BitPrinter

open MatrixCompile MatrixCompile.Command MatrixProgram

variable {κ ι : Type}

/-- Store the affine index in the destination register for the duration
of the body, then clear the two registers used for the calculation. -/
def withSlot (src dst factor loop scratch : κ) (a b : ℕ) (body : Command κ ι) :
    Command κ ι :=
  .seq (numeral factor a)
    (.seq (multiplyAdd factor src dst loop scratch)
      (.seq (numeral dst b)
        (.seq body (.seq (clear dst) (clear factor)))))

variable [DecidableEq κ]

private theorem overwrite (v : Values κ) (i : κ) (x y : ℕ) :
    setReg (setReg v i x) i y = setReg v i y := by
  funext j
  by_cases hj : j = i <;> simp [hj]

/-- Preparing the index and restoring the registers cost a linear number
of idle ticks in the source value for fixed coefficients. -/
theorem exec_withSlot (src dst factor loop scratch : κ)
    (hsd : src ≠ dst) (hsf : src ≠ factor) (hsl : src ≠ loop) (hss : src ≠ scratch)
    (hdf : dst ≠ factor) (hdl : dst ≠ loop) (hds : dst ≠ scratch)
    (hfl : factor ≠ loop) (hfs : factor ≠ scratch) (hls : loop ≠ scratch)
    (a b : ℕ) (body : Command κ ι) (v : Values κ)
    (hd : v dst = 0) (hf : v factor = 0) (hl : v loop = 0) (hs : v scratch = 0)
    (tape : List (Op ι)) (B : ℕ)
    (hbody : let w := setReg (setReg v factor a) dst (a * v src + b)
      ∃ xs, Exec body w xs w ∧ xs.filter Op.active = tape ∧ xs.length ≤ B) :
    ∃ xs, Exec (withSlot src dst factor loop scratch a b body) v xs v ∧
      xs.filter Op.active = tape ∧ xs.length ≤ B + 20*(a+b+1)*(v src+2) := by
  obtain ⟨xs, he, ht, hb⟩ := hbody
  have ha := exec_numeral (ι := ι) factor a v
  rw [hf, zero_add] at ha
  have hm := exec_multiplyAdd (ι := ι) hfl hfs hsl hss hsd hdl hds hls
    (setReg v factor a) (by simp [hfl.symm, hl]) (by simp [hfs.symm, hs])
  rw [setReg_self, setReg_other _ hsf, setReg_other _ hdf, hd, zero_add] at hm
  have hplus := exec_numeral (ι := ι) dst b (setReg (setReg v factor a) dst (a * v src))
  rw [setReg_self, overwrite] at hplus
  have hcd := exec_clear (ι := ι) dst (setReg (setReg v factor a) dst (a * v src + b))
  have hdst : setReg v factor a dst = 0 := by simp [hdf, hd]
  rw [setReg_self, overwrite, ← hdst, setReg_value] at hcd
  have hcf := exec_clear (ι := ι) factor (setReg v factor a)
  rw [setReg_self, overwrite, ← hf, setReg_value] at hcf
  refine ⟨_, ha.seq (hm.seq (hplus.seq (he.seq (hcd.seq hcf)))), ?_, ?_⟩
  · simp [ht, Op.active]
  · simp only [List.length_append, List.length_replicate]
    nlinarith [Nat.zero_le (a * v src), Nat.zero_le (b * v src)]

end Networks.BitPrinter

#print axioms Networks.BitPrinter.exec_withSlot
