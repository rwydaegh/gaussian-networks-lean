import Networks.ExactComplete
import Networks.RangeResponse

/-!
The response is computed uniformly from strict rational cuts. The input
can be any real in the neighborhood. Two c.e. relations fixed before the
input transform its lower and upper cuts separately, with one rational
input test per successful output certificate.
-/

noncomputable section
namespace Networks.Exact
open Capacity Range Range.Response

/-- An enumeration operator on the two strict cuts of an arbitrary input.
The same pair of c.e. relations works at all points of the domain. -/
def CutComputableOn (F : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∃ L U : QCode × QCode → Prop, REPred L ∧ REPred U ∧
    ∀ x ∈ S, ∀ q : QCode,
      ((q.val : ℝ) < F x ↔ ∃ z : QCode, L (q,z) ∧ (z.val : ℝ) < x) ∧
      (F x < (q.val : ℝ) ↔ ∃ z : QCode, U (q,z) ∧ x < (z.val : ℝ))

private theorem exists_between_code {x y : ℝ} (h : x < y) :
    ∃ z : QCode, x < (z.val : ℝ) ∧ (z.val : ℝ) < y := by
  obtain ⟨q, hq⟩ := exists_rat_btwn h
  obtain ⟨z, rfl⟩ := QCode.surjective_val q
  exact ⟨z, hq⟩

/-- The rational tests for the split can be enumerated independently of
the core capacity, which need not be computable or even left-c.e. -/
theorem Calibration.cut_computable {k : ℕ} {T C₀ K : ℝ} (A : Calibration k T C₀ K) :
    CutComputableOn A.U {x | |x - C₀| < A.radius} := by
  obtain ⟨hc, hu⟩ := effective_trial A
  let β := (QCode × QCode) × QCode
  have hc' : Effective (fun p : β => trialC A (sample p.2)) := hc.comp Computable.snd
  have hu' : Effective (fun p : β => trialU A (sample p.2)) := hu.comp Computable.snd
  have hq : Effective (fun p : β => (p.1.1.val : ℝ)) :=
    Effective.ofQR (QR.code (Computable.fst.comp Computable.fst))
  have hz : Effective (fun p : β => (p.1.2.val : ℝ)) :=
    Effective.ofQR (QR.code (Computable.snd.comp Computable.fst))
  let L := fun (p : QCode × QCode) (w : QCode) =>
    trialC A (sample w) < (p.2.val : ℝ) ∧ (p.1.val : ℝ) < trialU A (sample w)
  let U := fun (p : QCode × QCode) (w : QCode) =>
    (p.2.val : ℝ) < trialC A (sample w) ∧ trialU A (sample w) < (p.1.val : ℝ)
  refine ⟨fun p => ∃ w, L p w, fun p => ∃ w, U p w,
    re_exists (R := L) (re_and (hc'.lt hz) (hq.lt hu')),
    re_exists (R := U) (re_and (hz.lt hc') (hu'.lt hq)), ?_⟩
  intro x hx q
  rw [lower_iff A hx, upper_iff A hx]
  constructor
  · constructor
    · rintro ⟨w, hw, hw'⟩
      obtain ⟨z, hz₁, hz₂⟩ := exists_between_code hw
      exact ⟨z, ⟨w, hz₁, hw'⟩, hz₂⟩
    · rintro ⟨z, ⟨w, hw, hw'⟩, hz'⟩
      exact ⟨w, hw.trans hz', hw'⟩
  · constructor
    · rintro ⟨w, hw, hw'⟩
      obtain ⟨z, hz₁, hz₂⟩ := exists_between_code hw
      exact ⟨z, ⟨w, hz₂, hw'⟩, hz₁⟩
    · rintro ⟨z, ⟨w, hw, hw'⟩, hz'⟩
      exact ⟨w, hz'.trans hw, hw'⟩

/-- The manuscript's exact-capacity proposition with a uniform
computability conclusion in the rational cut representation. -/
theorem exact_proposition {k : ℕ} {T C₀ K : ℝ} (hk : 0 < k) (hT : 0 < T)
    (hs : T < 1 / (40 * (k : ℝ))) (hc : 0 ≤ C₀) (hcs : C₀ ≤ 3 * (k : ℝ) * T / 4)
    (hK : 0 ≤ K) :
    ∃ A : Calibration k T C₀ K, 0 < A.radius ∧
      CutComputableOn A.U {x | |x - C₀| < A.radius} ∧
      (∀ C : ℝ, |C - C₀| < A.radius →
        AnalyticAt ℝ A.U C ∧ 0 < deriv A.U C ∧ 0 < A.U C ∧ A.U C < 6 * (k : ℝ)^2 * T) ∧
      ∀ (H : ScalarIC (Fin k)) (r : Fin k → ℝ) (g : ℚ), 0 ≤ g →
        (∀ i, H.power i = 1) → r ∈ H.region → (∀ i, 0 < r i ∧ r i < 3*T/4) →
        |(∑ i, r i) - C₀| < A.radius → H.DependencePrice (∑ i, r i) K →
        ∃ G : Gains k (Fin k), G.PositiveDyadic ∧ Matched A G ∧
          (channel H G g).capacity = A.U (∑ i, r i) + D g ∧
          (channel H G g).averageCapacity = A.U (∑ i, r i) + D g ∧
          (channel H G g).maximalCapacity = A.U (∑ i, r i) + D g ∧
          (IsComputableReal (channel H G g).capacity ↔ IsComputableReal H.sumCapacity) := by
  obtain ⟨A⟩ := exists_calibration hk hT hs hc hcs hK
  exact ⟨A, A.radius_pos, A.cut_computable, fun C h =>
    ⟨A.analyticAt_U h, A.deriv_U_pos h, A.U_size h⟩, calibrated_capacity A hs⟩

end Networks.Exact

#print axioms Networks.Exact.exact_proposition
#print axioms Networks.Exact.Calibration.cut_computable
