import Networks.RangeLog
import Networks.RangeResponseRoot

/-! Uniform effective evaluation of the calibrated scalar response. -/

noncomputable section

namespace Networks.Range

open Capacity Exact Response
open scoped Computability

private theorem qr_sample : QR sample := by
  classical
  have hq : QR (fun q : QCode => (q.val : ℝ)) := QR.code Computable.id
  have hzero : QR (fun _ : QCode => (0 : ℝ)) := by simpa using QR.const (α := QCode) 0
  have hone : QR (fun _ : QCode => (1 : ℝ)) := by simpa using QR.const (α := QCode) 1
  have hhalf : QR (fun _ : QCode => (1 / 2 : ℝ)) := by
    simpa using QR.const (α := QCode) (1 / 2)
  exact QR.ite (hzero.lt hq) (QR.ite (hq.lt hone) hq hhalf) hhalf

theorem effective_trial {k : ℕ} {T C₀ K : ℝ} (A : Calibration k T C₀ K) :
    Effective (fun q => trialC A (sample q)) ∧ Effective (fun q => trialU A (sample q)) := by
  have hone : QR (fun _ : QCode => (1 : ℝ)) := by simpa using QR.const (α := QCode) 1
  have htwo : QR (fun _ : QCode => (2 : ℝ)) := by simpa using QR.const (α := QCode) 2
  have hhalf : QR (fun _ : QCode => (1 / 2 : ℝ)) := by
    simpa using QR.const (α := QCode) (1 / 2)
  have hl := QR.const (α := QCode) A.l
  have hu := QR.const (α := QCode) A.u
  have hp : QR (fun q => power (sample q)) := hone.sub (qr_sample.pow 2)
  have hfLog := (((hone.add (hl.pow 2)).add (hu.pow 2)).add
    (((htwo.mul hl).mul hu).mul qr_sample)).log (fun q => by
      have hlpos := A.l_pos
      have hupos := A.u_pos
      have hqpos := (sample_mem q).1
      positivity)
  have hjLog := (hone.add ((hl.pow 2).mul hp)).log (fun q => by
    have hqpos := (power_mem (sample_mem q)).1
    positivity)
  have hf : Effective (fun q => f A.l A.u (power (sample q))) :=
    (hfLog.mulQR hhalf).congr (fun q => by
      rw [f_power A (sample_mem q).1.le]
      ring)
  have hj : Effective (fun q => j A.l (power (sample q))) :=
    (hjLog.mulQR hhalf).congr (fun q => by
      dsimp [j]
      ring)
  have hb : Effective (fun _ : QCode => D A.b) :=
    Effective.const (D_computable (IsComputableReal.ratCast A.b))
  have hdg := D_computable (IsComputableReal.ratCast A.dg)
  have he := D_computable (IsComputableReal.ratCast A.e)
  have hk := IsComputableReal.natCast k
  have hd : Effective (fun _ : QCode => (k : ℝ) * D A.dg) :=
    Effective.const (hk.mul hdg)
  have hbase : Effective (fun _ : QCode => (k : ℝ) * k * (D A.e + D A.dg)) :=
    Effective.const ((hk.mul hk).mul (he.add hdg))
  exact ⟨hd.sub ((hj.add hb).sub hf), hbase.add hf⟩

/-- An effective family of core capacities has an effective family of calibrated
response values wherever the split is defined by the calibration. -/
theorem effective_response {α : Type} [Primcodable α] {k : ℕ} {T C₀ K : ℝ}
    (A : Calibration k T C₀ K) {C : α → ℝ} (hc : Effective C)
    (hnear : ∀ a, |C a - C₀| < A.radius) : Effective (fun a => A.U (C a)) := by
  obtain ⟨hcTest, huTest⟩ := effective_trial A
  let β := (α × QCode) × QCode
  have hC : Effective (fun p : β => C p.1.1) :=
    hc.comp (Computable.fst.comp Computable.fst)
  have hR : Effective (fun p : β => (p.1.2.val : ℝ)) :=
    Effective.ofQR (QR.code (Computable.snd.comp Computable.fst))
  have hct : Effective (fun p : β => trialC A (sample p.2)) := hcTest.comp Computable.snd
  have hut : Effective (fun p : β => trialU A (sample p.2)) := huTest.comp Computable.snd
  have hlo : REPred (fun p : α × QCode => ∃ q : QCode,
      trialC A (sample q) < C p.1 ∧ (p.2.val : ℝ) < trialU A (sample q)) :=
    re_exists
      (R := fun p q => trialC A (sample q) < C p.1 ∧
        (p.2.val : ℝ) < trialU A (sample q))
      (re_and (hct.lt hC) (hR.lt hut))
  have hup : REPred (fun p : α × QCode => ∃ q : QCode,
      C p.1 < trialC A (sample q) ∧ trialU A (sample q) < (p.2.val : ℝ)) :=
    re_exists
      (R := fun p q => C p.1 < trialC A (sample q) ∧
        trialU A (sample q) < (p.2.val : ℝ))
      (re_and (hC.lt hct) (hut.lt hR))
  exact ⟨hlo.of_eq (fun p => (lower_iff A (hnear p.1)).symm),
    hup.of_eq (fun p => (upper_iff A (hnear p.1)).symm)⟩

end Networks.Range
