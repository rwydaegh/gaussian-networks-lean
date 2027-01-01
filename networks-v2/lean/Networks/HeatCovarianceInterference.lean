import Networks.HeatCovariance
import Networks.HeatInterface

/-! Interference covariance with the physical gains and the degree-dependent
Loewner comparison from the heat argument. -/

noncomputable section

open scoped BigOperators Classical
open Finset Matrix Letters.Channel

namespace Networks.Heat

variable {Ω ι : Type*} [Fintype Ω] {n : ℕ}

theorem covariance_smul (p : Ω → ℝ) (X : Ω → Space n) (a : ℝ) :
    covariance p (fun ω => a • X ω) = a ^ 2 • covariance p X := by
  have hc (ω : Ω) (i : Fin n) : center p (fun z => a • X z) ω i = a * center p X ω i := by
    simp only [center_apply, PiLp.smul_apply, smul_eq_mul, mean_apply, mul_sub, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun z _ => by ring
  ext i j
  simp only [covariance, hc, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω _ => by ring

/-- Pairwise projected covariances are dominated by the arithmetic mean of
the corresponding projected variances, times the correlation bound. -/
def PairwiseCovarianceBound (p : Ω → ℝ) (σ : ℝ) (s : Finset ι) (X : ι → Ω → Space n) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x : Fin n → ℝ,
    let f := fun ω => component x (center p (X i) ω)
    let g := fun ω => component x (center p (X j) ω)
    |∑ ω, p ω * (f ω * g ω)| ≤
      σ / 2 * ((∑ ω, p ω * f ω ^ 2) + ∑ ω, p ω * g ω ^ 2)

private theorem projected_sum_bound (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    {σ : ℝ} (hσ : 0 ≤ σ) (s : Finset ι) (X : ι → Ω → Space n)
    (hpair : PairwiseCovarianceBound p σ s X) (x : Fin n → ℝ) :
    let T := covariance p (fun ω => ∑ i ∈ s, X i ω)
    let T₀ := ∑ i ∈ s, covariance p (X i)
    |x ⬝ᵥ (T *ᵥ x) - x ⬝ᵥ (T₀ *ᵥ x)| ≤ (s.card : ℝ) * σ * (x ⬝ᵥ (T₀ *ᵥ x)) := by
  let f (i : ι) (ω : Ω) := component x (center p (X i) ω)
  let q (i : ι) := ∑ ω, p ω * f i ω ^ 2
  let r (i j : ι) := ∑ ω, p ω * (f i ω * f j ω)
  let d (i j : ι) := r i j - if j = i then q i else 0
  have hq (i : ι) : 0 ≤ q i := Finset.sum_nonneg fun ω _ => mul_nonneg (hp ω) (sq_nonneg _)
  have he (i : ι) : r i i = q i := by simp [r, q, pow_two]
  have hdiag : x ⬝ᵥ ((∑ i ∈ s, covariance p (X i)) *ᵥ x) = ∑ i ∈ s, q i := by
    simp [Matrix.sum_mulVec, dotProduct_sum, covariance_quad, q, f]
  have hexpand : x ⬝ᵥ (covariance p (fun ω => ∑ i ∈ s, X i ω) *ᵥ x)
      = ∑ i ∈ s, ∑ j ∈ s, r i j := by
    simp only [covariance_quad, component_center_sum, pow_two, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ω _ => ?_
    change p ω * (f j ω * f i ω) = p ω * (f i ω * f j ω)
    rw [mul_comm (f j ω)]
  have hdelta : ∑ i ∈ s, ∑ j ∈ s, d i j = (∑ i ∈ s, ∑ j ∈ s, r i j) - ∑ i ∈ s, q i := by
    simp only [d, Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by simp [hi]
  have hterm (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) :
      |d i j| ≤ σ / 2 * (q i + q j) := by
    by_cases hji : j = i
    · subst j
      simpa only [d, he, ite_true, sub_self, abs_zero] using
        mul_nonneg (div_nonneg hσ (by norm_num)) (add_nonneg (hq i) (hq i))
    · simpa only [d, hji, ite_false, sub_zero] using hpair i hi j hj (Ne.symm hji) x
  have htotal : ∑ i ∈ s, ∑ j ∈ s, σ / 2 * (q i + q j) =
      (s.card : ℝ) * σ * (∑ i ∈ s, q i) := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  dsimp only
  rw [hdiag, hexpand, ← hdelta, ← htotal]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i hi =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => hterm i hi j hj))

/-- Covariance of a sum lies on both sides of the sum of separate covariances. -/
theorem covarianceSumComparison (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    {σ : ℝ} (hσ : 0 ≤ σ) (s : Finset ι) (X : ι → Ω → Space n)
    (hpair : PairwiseCovarianceBound p σ s X) {m : ℕ} (hm : s.card ≤ m) :
    let T := covariance p (fun ω => ∑ i ∈ s, X i ω)
    let T₀ := ∑ i ∈ s, covariance p (X i)
    let κ := 1 - (m : ℝ) * σ
    (T - κ • T₀).PosSemidef ∧ ((2 - κ) • T₀ - T).PosSemidef := by
  dsimp only
  let T := covariance p (fun ω => ∑ i ∈ s, X i ω)
  let T₀ := ∑ i ∈ s, covariance p (X i)
  have hT := covariance_isHermitian p (fun ω => ∑ i ∈ s, X i ω)
  have hT₀ : T₀.PosSemidef := by
    exact Matrix.posSemidef_sum _ fun i _ => covariance_posSemidef p (X i) hp
  have hbound (x : Fin n → ℝ) : |x ⬝ᵥ (T *ᵥ x) - x ⬝ᵥ (T₀ *ᵥ x)| ≤
      (m : ℝ) * σ * (x ⬝ᵥ (T₀ *ᵥ x)) := by
    have hx : 0 ≤ x ⬝ᵥ (T₀ *ᵥ x) := by simpa only [star_trivial] using hT₀.dotProduct_mulVec_nonneg x
    exact (projected_sum_bound p hp hσ s X hpair x).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hσ) hx)
  change (T - (1 - (m : ℝ) * σ) • T₀).PosSemidef ∧
    ((2 - (1 - (m : ℝ) * σ)) • T₀ - T).PosSemidef
  constructor
  · apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (hT.sub (hT₀.isHermitian.smul (IsSelfAdjoint.all _)))
    intro x
    simp only [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul]
    linarith [(abs_le.mp (hbound x)).1]
  · apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      ((hT₀.isHermitian.smul (IsSelfAdjoint.all _)).sub hT)
    intro x
    simp only [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul]
    linarith [(abs_le.mp (hbound x)).2]

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Sources entering the interference at a receiver. A false tag is an
incoming A word, and a true tag is the local B word. -/
def interferenceSources (E : Finset (V × V)) (i : V) : Finset (V × Bool) :=
  insert (i, true) ((incoming E i).image fun j => (j, false))

/-- The weighted interference terms appearing before addition of noise. -/
def interferenceTerm (ξ : ℝ) (A B : V → Ω → Space n) (j : V × Bool) (ω : Ω) : Space n :=
  if j.2 then B j.1 ω else Real.sqrt ξ • A j.1 ω

/-- The actual interference before any receiver noise is added. -/
def interferenceWord (E : Finset (V × V)) (ξ : ℝ) (A B : V → Ω → Space n) (i : V) (ω : Ω) :
    Space n := B i ω + ∑ j ∈ incoming E i, Real.sqrt ξ • A j ω

/-- The interference covariance for the same marginal laws with independent senders. -/
def independentInterferenceCovariance (E : Finset (V × V)) (p : Ω → ℝ) (ξ : ℝ)
    (A B : V → Ω → Space n) (i : V) : Matrix (Fin n) (Fin n) ℝ :=
  covariance p (B i) + ξ • ∑ j ∈ incoming E i, covariance p (A j)

private theorem sum_interferenceSources {M : Type*} [AddCommMonoid M]
    (E : Finset (V × V)) (i : V) (G : V × Bool → M) :
    ∑ j ∈ interferenceSources E i, G j = G (i, true) + ∑ j ∈ incoming E i, G (j, false) := by
  have hinj : Function.Injective (fun j : V => (j, false)) := fun _ _ h => congrArg Prod.fst h
  simp [interferenceSources, Finset.sum_insert, Finset.sum_image hinj.injOn]

theorem interferenceSources_subset (E : Finset (V × V)) (i : V) :
    interferenceSources E i ⊆ senders E i := by
  intro j hj
  simp only [interferenceSources, Finset.mem_insert, Finset.mem_image] at hj
  rcases hj with rfl | ⟨k, hk, rfl⟩
  · simp [senders, neighborhood]
  · simp [senders, neighborhood, hk]

theorem interferenceSources_card (E : Finset (V × V)) (i : V) :
    (interferenceSources E i).card = (incoming E i).card + 1 := by
  have hinj : Function.Injective (fun j : V => (j, false)) := fun _ _ h => congrArg Prod.fst h
  simp [interferenceSources, Finset.card_insert_of_notMem, Finset.card_image_of_injective _ hinj]

/-- The heat-covariance comparison for the physical interference word. -/
theorem interferenceCovarianceComparison (E : Finset (V × V)) {Δ : ℕ} (hE : Bounded Δ E)
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) {σ ξ : ℝ} (hσ : 0 ≤ σ) (hξ : 0 ≤ ξ)
    (A B : V → Ω → Space n) (i : V)
    (hpair : PairwiseCovarianceBound p σ (interferenceSources E i) (interferenceTerm ξ A B)) :
    let T := covariance p (interferenceWord E ξ A B i)
    let T₀ := independentInterferenceCovariance E p ξ A B i
    let κ := 1 - ((Δ : ℝ) + 1) * σ
    (T - κ • T₀).PosSemidef ∧ ((2 - κ) • T₀ - T).PosSemidef := by
  have hcard : (interferenceSources E i).card ≤ Δ + 1 := by
    rw [interferenceSources_card]
    exact Nat.add_le_add_right (hE.indegree i) 1
  have h := covarianceSumComparison p hp hσ (interferenceSources E i) (interferenceTerm ξ A B)
    hpair hcard
  dsimp only at h ⊢
  have hword : (fun ω => ∑ j ∈ interferenceSources E i, interferenceTerm ξ A B j ω) =
      interferenceWord E ξ A B i := by
    funext ω
    rw [sum_interferenceSources]
    simp [interferenceTerm, interferenceWord]
  have hcov : ∑ j ∈ interferenceSources E i, covariance p (interferenceTerm ξ A B j) =
      independentInterferenceCovariance E p ξ A B i := by
    rw [sum_interferenceSources]
    change covariance p (B i) + (∑ j ∈ incoming E i, covariance p (fun ω => Real.sqrt ξ • A j ω))
      = independentInterferenceCovariance E p ξ A B i
    simp [covariance_smul, Real.sq_sqrt hξ, independentInterferenceCovariance, Finset.smul_sum]
  simpa only [hword, hcov, Nat.cast_add, Nat.cast_one] using h

open CoreScore Lupin

/-- At the A receiver the physical interference is the weak amplitude times
the interference word. The diagonal A gain has already been removed. -/
theorem draftInterference_eq_interferenceWord (E : Finset (V × V)) {Δ : ℕ}
    (hE : Bounded Δ E) (l : Links) (w : Ω → V × Bool → Space n)
    (i : V) (ω : Ω) :
    draftInterference (incoming E) l (w ω) (i, false) =
      (l.weak : ℝ) • interferenceWord E (physicalXi l)
        (fun j z => w z (j, false)) (fun j z => w z (j, true)) i ω := by
  let a := fun j : V => w ω (j, false)
  let b := fun j : V => w ω (j, true)
  have he : 0 ≤ (l.edge : ℝ) := by exact_mod_cast l.edge_pos.le
  have hno : i ∉ incoming E i := fun hi => hE.loopless i (mem_incoming.mp hi)
  have ha :
      (∑ j : V, (draftRawGain (incoming E) l (i, false) (j, false) : ℝ) • a j) =
        a i + (l.weak : ℝ) • ∑ j ∈ incoming E i, (l.edge : ℝ) • a j := by
    calc
      _ = ∑ j : V, ((if j = i then a j else 0) +
          (if j ∈ incoming E i then (l.weak : ℝ) • (l.edge : ℝ) • a j else 0)) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hij : i = j
        · subst j
          simp [draftRawGain, hno]
        · by_cases hj : j ∈ incoming E i <;>
            simp [draftRawGain, hij, Ne.symm hij, hj, Rat.cast_mul, smul_smul]
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.smul_sum]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hb :
      (∑ j : V, (draftRawGain (incoming E) l (i, false) (j, true) : ℝ) • b j) =
        (l.weak : ℝ) • b i := by
    rw [Finset.sum_eq_single i]
    · simp [draftRawGain]
    · intro j _ hj
      simp [draftRawGain, Ne.symm hj]
    · simp
  rw [draftInterference, draftSignal, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Finset.sum_add_distrib]
  change ((∑ j : V, (draftRawGain (incoming E) l (i, false) (j, true) : ℝ) • b j) +
    (∑ j : V, (draftRawGain (incoming E) l (i, false) (j, false) : ℝ) • a j)) -
    (draftRawGain (incoming E) l (i, false) (i, false) : ℝ) • a i = _
  rw [ha, hb]
  simp only [interferenceWord, physicalXi, Real.sqrt_sq he, draftRawGain, ite_true,
    Rat.cast_one, one_smul, smul_add]
  change (l.weak : ℝ) • b i + (a i + (l.weak : ℝ) •
    (∑ j ∈ incoming E i, (l.edge : ℝ) • a j)) - a i =
      (l.weak : ℝ) • b i + (l.weak : ℝ) • (∑ j ∈ incoming E i, (l.edge : ℝ) • a j)
  abel

theorem sqrt_physicalT_eq (l : Links) : Real.sqrt (physicalT l) = (l.weak : ℝ) := by
  rw [physicalT, Real.sqrt_sq]
  exact_mod_cast l.weak_pos.le

/-- The shift in N is the normalized interference word times the weak gain. -/
theorem draftInterference_false_eq (E : Finset (V × V)) {Δ : ℕ}
    (hE : Bounded Δ E) (l : Links) (w : Ω → V × Bool → Space n)
    (i : V) (ω : Ω) :
    draftInterference (incoming E) l (w ω) (i, false) =
      Real.sqrt (physicalT l) • interferenceWord E (physicalXi l)
        (fun j z => w z (j, false)) (fun j z => w z (j, true)) i ω := by
  rw [sqrt_physicalT_eq, draftInterference_eq_interferenceWord E hE]

/-- The shift in V is the A word plus the weak interference shift. -/
theorem draftSignal_false_eq (E : Finset (V × V)) {Δ : ℕ}
    (hE : Bounded Δ E) (l : Links) (w : Ω → V × Bool → Space n)
    (i : V) (ω : Ω) :
    draftSignal (incoming E) l (w ω) (i, false) =
      w ω (i, false) + Real.sqrt (physicalT l) • interferenceWord E (physicalXi l)
        (fun j z => w z (j, false)) (fun j z => w z (j, true)) i ω := by
  have h := draftInterference_false_eq E hE l w i ω
  simp only [draftInterference, draftRawGain, ite_true, Rat.cast_one, one_smul] at h
  rw [add_comm]
  exact sub_eq_iff_eq_add.mp h

/-- The shift in Y is the sum of the two words at the receiver's vertex. -/
theorem draftSignal_true_eq (E : Finset (V × V)) (l : Links)
    (w : Ω → V × Bool → Space n) (i : V) (ω : Ω) :
    draftSignal (incoming E) l (w ω) (i, true) = w ω (i, false) + w ω (i, true) := by
  rw [draftSignal, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp [Fintype.sum_bool, draftRawGain, add_comm]
  · intro j _ hj
    simp [Fintype.sum_bool, draftRawGain, Ne.symm hj]
  · simp

/-- The shift in W is the A word at the receiver's vertex. -/
theorem draftInterference_true_eq (E : Finset (V × V)) (l : Links)
    (w : Ω → V × Bool → Space n) (i : V) (ω : Ω) :
    draftInterference (incoming E) l (w ω) (i, true) = w ω (i, false) := by
  rw [draftInterference, draftSignal_true_eq E l w]
  simp [draftRawGain]

/-- The covariance of the unscaled interference shift in N is t times the
covariance of the normalized interference word. -/
theorem covariance_draftInterference_false (E : Finset (V × V)) {Δ : ℕ}
    (hE : Bounded Δ E) (l : Links) (p : Ω → ℝ) (w : Ω → V × Bool → Space n) (i : V) :
    covariance p (fun ω => draftInterference (incoming E) l (w ω) (i, false)) =
      physicalT l • covariance p
        (interferenceWord E (physicalXi l) (fun j z => w z (j, false)) (fun j z => w z (j, true)) i) := by
  simp_rw [draftInterference_eq_interferenceWord E hE l w i]
  rw [covariance_smul, physicalT]

end Networks.Heat
