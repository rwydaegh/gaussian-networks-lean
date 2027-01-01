import Networks.ExactThirdGate
import Networks.ExactThirdGaussian
import Networks.ExactMix

/-!
The extra cost of a final receiver when all gate labels are given.
Conditioning on those labels fixes the whole bypass transmission and
one of the two coherent transmissions in each cell.
-/

noncomputable section
namespace Networks.Exact.Phys

open MeasureTheory RelayChannel Letters.Channel Letters.ScoreTest
  Letters.Smoothed Letters.OutputDivergence ProbabilityTheory
open scoped ENNReal Classical

variable {k n : ℕ} (H : ScalarIC (Fin k)) (G : Gains k (Fin k)) (g : ℚ)
  (c : RelayCode (Node k (Fin k)) n)
local notation "N" => channel H G g
local notation "tx" => RelayChannel.transmit (channel H G g) c
local notation "Q" => project H G g c gatesAB
local notation "up" => upstream c destUpstream

def thirdCost : Node k (Fin k) → ℝ
  | .D t i => coherentLeftGain c.baseLaw (scale (G.dg : ℝ) (tx (.H t i)))
      (scale (G.dg : ℝ) (tx (.U t i)))
  | .Lout _ _ => 0
  | .Z => output c.baseLaw (mix G.l G.mu (tx .X) (tx .Y))
  | .branch => output c.baseLaw (scale (g : ℝ) (tx .rootBranch))
  | _ => 0

private theorem terminal_difference {v : Node k (Fin k)} (hv : v ∈ destBoundary)
    {X : c.Base → Space n} (hX : Measurable X)
    (hobs : ∀ w, (N).observed c v w = X w + w.2 v)
    (iX : Integrable (fun w => ‖X w‖ ^ 2) c.baseLaw) :
    let I := info c.baseLaw up ((N).observed c v)
    I ≠ ∞ ∧ I.toReal - (info c.baseLaw Q ((N).observed c v)).toReal =
      entropyGiven c.baseLaw Q X - noise n := by
  obtain ⟨hf, hi⟩ := noiseCut_info_at (N) c (destCut H G g) hv hobs iX
  have hm := measurable_project H G g c gatesAB
  let Z := fun w : c.Base => w.2 v
  have hZ : Measurable Z := (measurable_pi_apply v).comp measurable_snd
  have hz : c.baseLaw.map Z = stdGaussian (Space n) :=
    ((measurePreserving_eval _ v).comp measurePreserving_snd).map_eq
  have hd : Disjoint destUpstream {v} :=
    Set.disjoint_singleton_right.mpr (fun h => h hv)
  have hind : IndepFun up Z c.baseLaw := by
    simpa [Z, mask, Function.comp_def] using
      (upstream_indep c hd).comp measurable_id (measurable_pi_apply v)
  have hfac : (fun w => (Q w, X w)) = (fun w => (Q w, (N).observed c v w)) ∘ up := by
    funext w
    have h := congrFun (noiseCut_input_factor (N) c (destCut H G g) hv) w
    rw [hobs, add_sub_cancel_right] at h
    exact Prod.ext (gateAB_on_dest H G g c w).symm h
  have hind' : IndepFun (fun w => (Q w, X w)) Z c.baseLaw := by
    rw [hfac]
    exact hind.comp (hm.prodMk ((N).measurable_observed c v)) measurable_id
  have hq := (labelled_gaussian_info hm hX hZ hz hind' iX).2
  rw [← show (N).observed c v = fun w => X w + Z w from funext hobs] at hq
  exact ⟨hf, by rw [hi, hq]; ring⟩

private theorem terminal_unconditioned (hn : 0 < (n : ℝ))
    {v : Node k (Fin k)} (hv : v ∈ destBoundary)
    {X : c.Base → Space n} (hobs : ∀ w, (N).observed c v w = X w + w.2 v)
    (iX : Integrable (fun w => ‖X w‖ ^ 2) c.baseLaw) :
    let I := info c.baseLaw up ((N).observed c v)
    I ≠ ∞ ∧ (I.toReal - (info c.baseLaw Q ((N).observed c v)).toReal) / n ≤ output c.baseLaw X := by
  obtain ⟨hf, hi⟩ := noiseCut_info_at (N) c (destCut H G g) hv hobs iX
  refine ⟨hf, ?_⟩
  rw [hi]
  exact div_le_div_of_nonneg_right (sub_le_self _ ENNReal.toReal_nonneg) hn.le

set_option maxHeartbeats 1500000 in
theorem third_coordinate (hn : 0 < (n : ℝ)) (hp : (N).average c)
    {v : Node k (Fin k)} (hv : v ∈ destBoundary) :
    let I := info c.baseLaw up ((N).observed c v)
    I ≠ ∞ ∧ (I.toReal - (info c.baseLaw Q ((N).observed c v)).toReal) / n ≤ thirdCost H G g c v := by
  have hm := (N).measurable_transmit c
  have hq := measurable_project H G g c gatesAB
  rcases (mem_destBoundary v).mp hv with ⟨t,i,rfl⟩ | ⟨t,i,rfl⟩ | rfl | rfl
  · let A := scale (G.dg : ℝ) (tx (.H t i))
    let B := scale (G.dg : ℝ) (tx (.U t i))
    let X := coherentSignal A B
    have ha : Measurable A := (hm _).const_smul (G.dg : ℝ)
    have hb : Measurable B := (hm _).const_smul (G.dg : ℝ)
    have hx : Measurable X := by unfold X coherentSignal; fun_prop
    have ix := coherentSignal_energy ha hb (scale_energy _ (hp.2 _).1) (scale_energy _ (hp.2 _).1)
    have hobs (w : c.Base) : (N).observed c (.D t i) w = X w + w.2 (.D t i) := by
      rw [Wiring.observed_D]
      dsimp [X, coherentSignal, A, B, scale]
      module
    obtain ⟨hf, he⟩ := terminal_difference H G g c hv hx hobs ix
    obtain ⟨f, hf', hfac⟩ := txHL_gate_factor H G g c t i
    have hA : A = (fun x => (G.dg : ℝ) • (f x).1) ∘ Q := by
      funext w
      exact congrArg (fun y : Space n × Space n => (G.dg : ℝ) • y.1) (congrFun hfac w)
    have hle : entropyGiven c.baseLaw Q X ≤ entropyGiven c.baseLaw A X := by
      have h := entropyGiven_refinement hq hx ix (hf'.fst.const_smul (G.dg : ℝ))
      exact hA.symm ▸ h
    refine ⟨hf, ?_⟩
    rw [he]
    exact div_le_div_of_nonneg_right (sub_le_sub_right hle _) hn.le
  · let X := scale (G.e : ℝ) (tx (.L t i))
    have hx : Measurable X := (hm _).const_smul (G.e : ℝ)
    have ix := scale_energy (G.e : ℝ) (hp.2 (.L t i)).1
    obtain ⟨hf, he⟩ := terminal_difference H G g c hv hx
      (fun w => Wiring.observed_Lout H G g c w t i) ix
    obtain ⟨f, hf', hfac⟩ := txHL_gate_factor H G g c t i
    have hX : X = (fun x => (G.e : ℝ) • (f x).2) ∘ Q := by
      funext w
      exact congrArg (fun y : Space n × Space n => (G.e : ℝ) • y.2) (congrFun hfac w)
    have hzero : entropyGiven c.baseLaw Q X = noise n := by
      have hh := entropyGiven_translate (μ := c.baseLaw) hq
        (measurable_const (a := (0 : Space n)))
        (f := fun x => (G.e : ℝ) • (f x).2) (hf'.snd.const_smul (G.e : ℝ))
      simp only [zero_add] at hh
      rw [hX, Function.comp_def, hh, Letters.GaussianChannel.entropyGiven_indep hq measurable_const
        (indepFun_const_left _ _)]
      simp [noise, entropy, density]
    refine ⟨hf, ?_⟩
    rw [he, hzero, sub_self, zero_div]
    exact le_rfl
  · exact terminal_unconditioned H G g c hn hv
      (X := mix G.l G.mu (tx .X) (tx .Y)) (fun w => Wiring.observed_Z H G g c w)
      (mix_energy _ _ (hm _) (hm _) (hp.2 _).1 (hp.2 _).1)
  · exact terminal_unconditioned H G g c hn hv
      (X := scale (g : ℝ) (tx .rootBranch)) (fun w => Wiring.observed_branch H G g c w)
      (scale_energy _ (hp.2 _).1)

end Networks.Exact.Phys

#print axioms Networks.Exact.Phys.third_coordinate
