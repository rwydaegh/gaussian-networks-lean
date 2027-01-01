import Networks.SeedExprDivBody

/-! Division and remainder of unary counters, with a fixed set of work registers. -/

namespace Networks.SeedExprDiv
open MatrixCompile MatrixCompile.Command MatrixProgram

variable {κ ι : Type} [DecidableEq κ]

private def positive (rem : Bool) (lhs dst pred cool loop tmp : κ) : Command κ ι :=
  .seq (copy pred cool tmp) <|
    .seq (forLoop lhs loop tmp (divBody rem dst pred cool tmp)) <|
      .seq (clear cool) (clear pred)

private theorem loopTape_idle (ticks : ℕ → ℕ) (r : ℕ) :
    let tape := loopTape (ι := ι) (fun s => List.replicate (ticks s) .idle) r
    tape = List.replicate tape.length .idle := by
  dsimp only
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [loopTape, List.length_cons, List.length_append, List.length_replicate,
      List.replicate_succ, List.replicate_add]
    rw [← ih]

private theorem result_le (rem : Bool) (a b : ℕ) : result rem a b ≤ a := by
  cases rem
  · exact Nat.div_le_self a b
  · exact Nat.mod_le a b

private theorem exec_positive (rem : Bool) {lhs dst pred cool loop tmp : κ}
    (hcl : cool ≠ loop) (hct : cool ≠ tmp) (hloopTmp : loop ≠ tmp)
    (hlc : lhs ≠ cool) (hll : lhs ≠ loop) (hlt : lhs ≠ tmp)
    (hdp : dst ≠ pred) (hdc : dst ≠ cool) (hdl : dst ≠ loop) (hdt : dst ≠ tmp)
    (hpc : pred ≠ cool) (hpl : pred ≠ loop) (hpt : pred ≠ tmp)
    (v : Values κ) (hd : v dst = 0) (hc : v cool = 0) (hl : v loop = 0) (ht : v tmp = 0)
    {M : ℕ} (hA : v lhs ≤ M) (hB : v pred ≤ M) :
    ∃ t : ℕ, Exec (positive (ι := ι) rem lhs dst pred cool loop tmp)
      v (List.replicate t .idle)
      (setReg (setReg v dst (result rem (v lhs) (v pred+1))) pred 0) ∧
      t ≤ 6*M*M + 17*M + 9 := by
  let a := v lhs
  let b := v pred
  let w := setReg v cool b
  have hw : w lhs = a := by simp [w, a, hlc]
  have hcopy := exec_copy (ι := ι) hpc hpt hct v ht
  rw [hc, Nat.zero_add] at hcopy
  let V (r : ℕ) :=
    setReg (setReg (setReg v dst (result rem (a-r) (b+1))) cool
      (b - (a-r)%(b+1))) loop r
  have hstart : V (w lhs) = setReg w loop (w lhs) := by
    have hd' : setReg v dst 0 = v := by rw [← hd, setReg_value]
    rw [hw]
    simp [V, w, result, hd']
  have hv : ∀ r ≤ w lhs, V r loop = r := by
    intro r _
    simp [V]
  have hstep (r : ℕ) (hr : r < a) :
      ∃ t : ℕ, Exec (divBody (ι := ι) rem dst pred cool tmp)
        (decrease (V (r+1)) loop) (List.replicate t .idle) (V r) ∧ t ≤ 6*M+4 := by
    let s := decrease (V (r+1)) loop
    let n := a - (r+1)
    have hsucc : n+1 = a-r := by dsimp [n]; omega
    have hsd : s dst = result rem n (b+1) := by simp [s, n, V, decrease, hdl, hdc]
    have hsc : s cool = b - n%(b+1) := by simp [s, n, V, decrease, hcl]
    have hsp : s pred = b := by simp [s, V, decrease, hpl, hpc, hdp.symm, b]
    have hst : s tmp = 0 := by
      simp [s, V, decrease, hloopTmp.symm, hct.symm, hdt.symm, ht]
    obtain ⟨t, he, ht'⟩ := exec_divBody (ι := ι) rem hdp hdc hdt hpc hpt hct s hst
    obtain ⟨hresult, hcool⟩ := result_succ rem n b
    rw [hsd, hsc, hsp, ← hresult, ← hcool, hsucc] at he
    have heq : setReg (setReg s dst (result rem (a-r) (b+1))) cool
        (b - (a-r)%(b+1)) = V r := by
      funext i
      by_cases hi : i = cool
      · subst i
        simp [V, hcl]
      · by_cases hi' : i = dst
        · subst i
          simp [V, hi, hdl]
        · by_cases hi'' : i = loop
          · subst i
            simp [s, V, decrease, hi, hi']
          · simp [s, V, decrease, hi, hi', hi'']
    rw [heq] at he
    refine ⟨t, he, ?_⟩
    rw [hsd, hsp] at ht'
    have hle := result_le rem n (b+1)
    have hn : n ≤ M := by dsimp [n, a]; omega
    change b ≤ M at hB
    omega
  classical
  let ticks (r : ℕ) := if hr : r < a then Classical.choose (hstep r hr) else 0
  have hbody (r : ℕ) (hr : r < w lhs) :
      Exec (divBody (ι := ι) rem dst pred cool tmp) (decrease (V (r+1)) loop)
        (List.replicate (ticks r) .idle) (V r) := by
    rw [hw] at hr
    simpa [ticks, hr] using (Classical.choose_spec (hstep r hr)).1
  have hlen (r : ℕ) (hr : r < a) : (List.replicate (ticks r) (Op.idle : Op ι)).length ≤ 6*M+4 := by
    simpa [ticks, hr] using (Classical.choose_spec (hstep r hr)).2
  have hfor := exec_forLoop (ι := ι) hll hlt hloopTmp (divBody rem dst pred cool tmp)
    w (by simp [w, hcl.symm, hl]) (by simp [w, hct.symm, ht]) V
    (fun r => List.replicate (ticks r) .idle) hstart hv hbody
  rw [hw] at hfor
  let tape := loopTape (ι := ι) (fun r => List.replicate (ticks r) .idle) a
  change Exec (forLoop lhs loop tmp (divBody rem dst pred cool tmp))
    w (List.replicate (5*a+2) .idle ++ tape) (V 0) at hfor
  have htape : tape = List.replicate tape.length .idle := loopTape_idle ticks a
  have htime : tape.length ≤ a*(6*M+4+1)+1 := loopTape_length _ _ _ hlen
  rw [htape] at hfor
  have hv0c : V 0 cool = b - a%(b+1) := by simp [V, hcl]
  have hv0p : (setReg (V 0) cool 0) pred = b := by simp [V, hpc, hpl, hdp.symm, b]
  have hclearC := exec_clear (ι := ι) cool (V 0)
  rw [hv0c] at hclearC
  have hclearP := exec_clear (ι := ι) pred (setReg (V 0) cool 0)
  rw [hv0p] at hclearP
  have hend : setReg (setReg (V 0) cool 0) pred 0 =
      setReg (setReg v dst (result rem a (b+1))) pred 0 := by
    funext i
    by_cases hi : i = pred
    · subst i
      simp
    · by_cases hi' : i = cool
      · subst i
        simp [hi, hdc.symm, hc]
      · by_cases hi'' : i = loop
        · subst i
          simp [V, hi, hi', hdl.symm, hl]
        · simp [V, hi, hi', hi'']
  rw [hend] at hclearP
  have he := hcopy.seq (hfor.seq (hclearC.seq hclearP))
  simp only [← List.replicate_add] at he
  refine ⟨_, he, ?_⟩
  have hcBound : b - a%(b+1) ≤ b := Nat.sub_le _ _
  have hab : a ≤ M := hA
  have hbb : b ≤ M := hB
  have hmul := Nat.mul_le_mul_right (6*M+4+1) hab
  nlinarith only [htime, hcBound, hab, hbb, hmul]

private def run (rem : Bool) (lhs rhs dst pred cool loop tmp : κ) : Command κ ι :=
  .seq (copy rhs pred tmp) <|
    .testDec pred (if rem then copy lhs dst tmp else .skip)
      (positive rem lhs dst pred cool loop tmp)

def div (lhs rhs dst pred cool loop tmp : κ) : Command κ ι :=
  run false lhs rhs dst pred cool loop tmp

def mod (lhs rhs dst pred cool loop tmp : κ) : Command κ ι :=
  run true lhs rhs dst pred cool loop tmp

private theorem exec_run (rem : Bool) {lhs rhs dst pred cool loop tmp : κ}
    (hregs : ([lhs, rhs, dst, pred, cool, loop, tmp] : List κ).Nodup)
    (v : Values κ) (hd : v dst = 0) (hp : v pred = 0) (hc : v cool = 0)
    (hl : v loop = 0) (ht : v tmp = 0) {M : ℕ} (ha : v lhs ≤ M) (hb : v rhs ≤ M) :
    ∃ t : ℕ, Exec (run (ι := ι) rem lhs rhs dst pred cool loop tmp) v (List.replicate t .idle)
      (setReg v dst (result rem (v lhs) (v rhs))) ∧ t ≤ 30*(M+1)^2 := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hregs
  obtain ⟨⟨hlr, hld, hlp, hlc, hll, hlt⟩, ⟨hrd, hrp, hrc, hrl, hrt⟩, ⟨hdp, hdc, hdl, hdt⟩,
    ⟨hpc, hpl, hpt⟩, ⟨hcl, hct⟩, hloopTmp⟩ := hregs
  let w := setReg v pred (v rhs)
  have he := exec_copy (ι := ι) hrp hrt hpt v ht
  rw [hp, Nat.zero_add] at he
  have hwp : w pred = v rhs := by simp [w]
  by_cases hz : v rhs = 0
  · have hw : w = v := by
      dsimp [w]
      rw [hz, ← hp, setReg_value]
    have htst : w pred = 0 := hwp.trans hz
    have hzero : ∃ t : ℕ, Exec (ι := ι) (if rem then copy lhs dst tmp else .skip)
        w (List.replicate t .idle) (setReg v dst (result rem (v lhs) (v rhs))) ∧
        t ≤ 5*M+2 := by
      rw [hw]
      cases rem
      · refine ⟨0, ?_, by omega⟩
        have hfinal : setReg v dst 0 = v := by rw [← hd, setReg_value]
        simpa [result, hz, hfinal] using (Exec.skip (ι := ι) v)
      · refine ⟨5*v lhs+2, ?_, by omega⟩
        simpa [result, hz, hd] using (exec_copy (ι := ι) hld hlt hdt v ht)
    obtain ⟨t, hzero, htime⟩ := hzero
    have hf := he.seq (Exec.testZero (b := positive rem lhs dst pred cool loop tmp) htst hzero)
    rw [← List.replicate_succ, ← List.replicate_add] at hf
    exact ⟨_, hf, by nlinarith only [hb, htime]⟩
  · let u := setReg v pred (v rhs-1)
    have hpre : decrease w pred = u := by
      rw [decrease_eq_setReg, hwp]
      funext i
      by_cases hi : i = pred <;> simp [hi, w, u]
    have hud : u dst = 0 := by simp [u, hdp, hd]
    have huc : u cool = 0 := by simp [u, Ne.symm hpc, hc]
    have hul : u loop = 0 := by simp [u, Ne.symm hpl, hl]
    have hut : u tmp = 0 := by simp [u, Ne.symm hpt, ht]
    have hua : u lhs = v lhs := by simp [u, hlp]
    have hub : u pred = v rhs-1 := by simp [u]
    obtain ⟨t, hpos, htime⟩ := exec_positive (ι := ι) rem hcl hct hloopTmp hlc hll hlt
      hdp hdc hdl hdt hpc hpl hpt u hud huc hul hut (M := M)
      (by rw [hua]; exact ha) (by rw [hub]; omega)
    have hval : u pred+1 = v rhs := by rw [hub]; omega
    rw [hua, hval] at hpos
    have hfinal : setReg (setReg u dst (result rem (v lhs) (v rhs))) pred 0 =
        setReg v dst (result rem (v lhs) (v rhs)) := by
      funext i
      by_cases hi : i = pred
      · subst i
        simp [Ne.symm hdp, hp]
      · by_cases hi' : i = dst
        · subst i
          simp [hi]
        · simp [u, hi, hi']
    rw [hfinal, ← hpre] at hpos
    have hf := he.seq (Exec.testPos (a := if rem then copy lhs dst tmp else .skip)
      (show 0 < w pred by rw [hwp]; omega) hpos)
    rw [← List.replicate_succ, ← List.replicate_add] at hf
    exact ⟨_, hf, by nlinarith only [hb, htime]⟩

/-- Compute natural quotient with four zeroed work registers and an idle tape. -/
theorem exec_div {lhs rhs dst pred cool loop tmp : κ}
    (hregs : ([lhs, rhs, dst, pred, cool, loop, tmp] : List κ).Nodup)
    (v : Values κ) (hd : v dst = 0) (hp : v pred = 0) (hc : v cool = 0)
    (hl : v loop = 0) (ht : v tmp = 0) {M : ℕ} (ha : v lhs ≤ M) (hb : v rhs ≤ M) :
    ∃ t : ℕ, Exec (div (ι := ι) lhs rhs dst pred cool loop tmp) v (List.replicate t .idle)
      (setReg v dst (v lhs / v rhs)) ∧ t ≤ 30*(M+1)^2 :=
  exec_run false hregs v hd hp hc hl ht ha hb

/-- Compute natural residue with four zeroed work registers and an idle tape. -/
theorem exec_mod {lhs rhs dst pred cool loop tmp : κ}
    (hregs : ([lhs, rhs, dst, pred, cool, loop, tmp] : List κ).Nodup)
    (v : Values κ) (hd : v dst = 0) (hp : v pred = 0) (hc : v cool = 0)
    (hl : v loop = 0) (ht : v tmp = 0) {M : ℕ} (ha : v lhs ≤ M) (hb : v rhs ≤ M) :
    ∃ t : ℕ, Exec (mod (ι := ι) lhs rhs dst pred cool loop tmp) v (List.replicate t .idle)
      (setReg v dst (v lhs % v rhs)) ∧ t ≤ 30*(M+1)^2 :=
  exec_run true hregs v hd hp hc hl ht ha hb

end Networks.SeedExprDiv

#print axioms Networks.SeedExprDiv.exec_div
#print axioms Networks.SeedExprDiv.exec_mod
