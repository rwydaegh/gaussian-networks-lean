import Networks.ExactEffective

/-!
The optional branch can be deleted without changing any other gain.
An erased digital sender can be replaced inside the receiver by a known
fixed word from its book. The two codes can use different books and block
lengths, but all auxiliary gains are selected once.
-/

noncomputable section
namespace Networks.Exact

open Parity (DecodesFamily superpose)
open Letters.Channel

variable {k : ℕ} {T C₀ K : ℝ}

section Separation

variable {ι : Type} {s : Finset ι} {r : ι → ℚ} {ζ η R : ℝ}

private theorem larger_separation (h : DecodesFamily s r ζ R) (hle : ζ ≤ η) :
    DecodesFamily s r η R := by
  intro n hn A _ _ _ _ book hp hsep
  exact h hn book hp fun i a b hab =>
    (mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _)).trans (hsep i a b hab)

/-- A decoder for the full family can decode any remaining sender after
one sender is removed. Add its fixed known contribution before decoding. -/
theorem decode_erase [DecidableEq ι] (h : DecodesFamily s r ζ R) (j : ι) (hj : j ∈ s) :
    DecodesFamily (s.erase j) r ζ R := by
  intro n hn A _ _ _ _ book hp hsep i hi
  obtain ⟨hne, his⟩ := Finset.mem_erase.mp hi
  obtain ⟨d, hm, hd⟩ := h hn book hp hsep i his
  let a₀ := Classical.arbitrary (A j)
  let y := (r j : ℝ) • book j a₀
  refine ⟨fun x => d (x + y), hm.comp (measurable_id.add measurable_const), ?_⟩
  intro a z hz
  let b := Function.update a j a₀
  have he : superpose s r book b = superpose (s.erase j) r book a + y := by
    unfold superpose
    rw [← Finset.sum_erase_add _ _ hj]
    congr 1
    · exact Finset.sum_congr rfl fun v hv => by
        simp only [b, Function.update_of_ne (Finset.mem_erase.mp hv).1]
    · simp [b, y]
  have hgood := hd b z hz
  rw [he, add_right_comm] at hgood
  simpa only [b, Function.update_of_ne hne] using hgood

variable {H : ScalarIC (Fin k)} {G : Gains k (Fin k)} {g : ℚ}

theorem DigitalGains.of_le (h : DigitalGains H G g ζ R) (hG : G.PositiveDyadic)
    (hle : ζ ≤ η) : DigitalGains H G g η R := by
  have hmul {x : ℚ} (hx : PosDyadic x) : (x : ℝ)*ζ ≤ x*η :=
    mul_le_mul_of_nonneg_left hle (by exact_mod_cast hx.1.le)
  exact ⟨h.source.trans_le (hmul hG.source),
    fun t i => (h.core t i).trans_le (hmul (hG.AtoE t i)),
    fun t i => larger_separation (h.localPair t i) hle, larger_separation h.allB hle,
    h.commonY.trans_le (hmul hG.WtoY), h.commonJ.trans_le (hmul hG.WtoJ),
    fun t i => larger_separation (h.column t i) hle, larger_separation h.sink hle⟩

theorem DigitalGains.without_branch (h : DigitalGains H G g ζ R) (hg : g ≠ 0) :
    DigitalGains H G 0 ζ R := by
  refine ⟨h.source, h.core, h.localPair, h.allB, h.commonY, h.commonJ, h.column, ?_⟩
  have hd : DecodesFamily (if g = 0 then Finset.univ.erase none else Finset.univ)
      (sinkGains G) ζ R := h.sink
  rw [ite_eq_right hg] at hd
  rw [ite_eq_left rfl]
  intro n hn
  exact decode_erase hd none (Finset.mem_univ _) hn

end Separation

private theorem fixed_gain_converse (A : Calibration k T C₀ K)
    (hs : T < 1 / (40 * (k : ℝ))) (H : ScalarIC (Fin k)) (G : Gains k (Fin k))
    (hm : Matched A G) (hUnit : ∀ i, H.power i = 1) (g : ℚ) :
    ConverseInput H G g := by
  intro n hn c hp
  obtain ⟨P, T₁, hf⟩ := Phys.observation_facts H G g hUnit c hn hp
  have hl : 0 < (G.l : ℝ) := by rw [hm.l]; exact A.l_pos
  have hu : 0 < (G.mu : ℝ) := by rw [hm.u]; exact A.u_pos
  have hd : (G.dg : ℝ)^2 ≤ 1 := by rw [hm.dg]; exact A.dg_sq_le_one hs
  obtain ⟨p, hp', hP⟩ := physical_accounts H G g c hn hp hl hu hd hf
  exact ⟨p, hp', P, T₁, hP⟩

/-- For each specified positive branch gain, one choice of all other
gains realizes both capacity formulas. The core is unchanged. -/
theorem calibrated_joint (A : Calibration k T C₀ K) (hs : T < 1 / (40 * (k : ℝ)))
    (H : ScalarIC (Fin k)) (r : Fin k → ℝ) (g : ℚ) (hg : 0 < g)
    (hUnit : ∀ i, H.power i = 1) (hr : r ∈ H.region)
    (hrT : ∀ i, 0 < r i ∧ r i < 3*T/4)
    (hC : |(∑ i, r i) - C₀| < A.radius) (hprice : H.DependencePrice (∑ i, r i) K) :
    ∃ G : Gains k (Fin k), G.PositiveDyadic ∧ Matched A G ∧
      (channel H G g).capacity = A.U (∑ i, r i) + D g ∧
      (channel H G g).averageCapacity = A.U (∑ i, r i) + D g ∧
      (channel H G g).maximalCapacity = A.U (∑ i, r i) + D g ∧
      (channel H G 0).capacity = A.U (∑ i, r i) ∧
      (channel H G 0).averageCapacity = A.U (∑ i, r i) ∧
      (channel H G 0).maximalCapacity = A.U (∑ i, r i) := by
  obtain ⟨δ, hδ, hwith⟩ := exists_lower_complete A H r g hg hrT hC
  obtain ⟨ε, hε, hwithout⟩ := exists_lower_zero A H r hrT hC
  obtain ⟨G, hG, hm, hd⟩ := exists_digital_gains A H g (R := 2) (lt_min hδ hε)
  have hc := fixed_gain_converse A hs H G hm hUnit
  have hl := hwith G hG hm (hd.of_le hG (min_le_left _ _))
  have hl₀ := hwithout G hG hm ((hd.without_branch hg.ne').of_le hG (min_le_right _ _))
  obtain ⟨hp, ha⟩ := capacity_eq A H G g r hm hUnit hr hrT hC hprice hl (hc g)
  obtain ⟨hp₀, ha₀⟩ := capacity_eq A H G 0 r hm hUnit hr hrT hC hprice hl₀ (hc 0)
  rw [show D ((0 : ℚ) : ℝ) = 0 by norm_num [D], add_zero] at hp₀ ha₀
  exact ⟨G, hG, hm, hp, ha, (channel H G g).maximalCapacity_eq_capacity.trans hp,
    hp₀, ha₀, (channel H G 0).maximalCapacity_eq_capacity.trans hp₀⟩


/-- The non-branch coefficients are numerically identical. At zero gain
the remaining three links of the branch vanish by branch_isolated. -/
theorem unchanged_off_branch (H : ScalarIC (Fin k)) (G : Gains k (Fin k)) (g : ℚ) :
    (∀ v, v ≠ .rootBranch → (channel H G g).source v = (channel H G 0).source v) ∧
    (∀ v u, ¬ branchEdge v u → (channel H G g).gain v u = (channel H G 0).gain v u) ∧
    (∀ v, v ≠ .branch → (channel H G g).sink v = (channel H G 0).sink v) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    cases v <;> first | rfl | exact (hv rfl).elim
  · intro v u h
    cases v <;> cases u <;> first | rfl | exact (h trivial).elim
  · intro v hv
    cases v <;> first | rfl | exact (hv rfl).elim

/-- The same network realizes both rates after deletion of the optional
branch. The calibration is chosen first. The large gains may depend on
the specified branch gain, and stay fixed when the branch is removed. -/
theorem exact_joint (hk : 0 < k) (hT : 0 < T)
    (hs : T < 1 / (40 * (k : ℝ))) (hc : 0 ≤ C₀) (hcs : C₀ ≤ 3 * (k : ℝ) * T / 4)
    (hK : 0 ≤ K) :
    ∃ A : Calibration k T C₀ K, 0 < A.radius ∧
      CutComputableOn A.U {x | |x - C₀| < A.radius} ∧
      (∀ C : ℝ, |C - C₀| < A.radius →
        AnalyticAt ℝ A.U C ∧ 0 < deriv A.U C ∧ 0 < A.U C ∧ A.U C < 6 * (k : ℝ)^2 * T) ∧
      ∀ (H : ScalarIC (Fin k)) (r : Fin k → ℝ) (g : ℚ), 0 < g →
        (∀ i, H.power i = 1) → r ∈ H.region → (∀ i, 0 < r i ∧ r i < 3*T/4) →
        |(∑ i, r i) - C₀| < A.radius → H.DependencePrice (∑ i, r i) K →
        ∃ G : Gains k (Fin k), G.PositiveDyadic ∧ Matched A G ∧
          (channel H G g).capacity = A.U (∑ i, r i) + D g ∧
          (channel H G g).averageCapacity = A.U (∑ i, r i) + D g ∧
          (channel H G g).maximalCapacity = A.U (∑ i, r i) + D g ∧
          (channel H G 0).capacity = A.U (∑ i, r i) ∧
          (channel H G 0).averageCapacity = A.U (∑ i, r i) ∧
          (channel H G 0).maximalCapacity = A.U (∑ i, r i) := by
  obtain ⟨A⟩ := exists_calibration hk hT hs hc hcs hK
  exact ⟨A, A.radius_pos, A.cut_computable, fun C h =>
    ⟨A.analyticAt_U h, A.deriv_U_pos h, A.U_size h⟩, calibrated_joint A hs⟩

end Networks.Exact

#print axioms Networks.Exact.calibrated_joint
#print axioms Networks.Exact.unchanged_off_branch
#print axioms Networks.Exact.exact_joint
