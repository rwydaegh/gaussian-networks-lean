import Networks.GapAugLowerPipeline
import Networks.GapLower

/-!
Coordinate embeddings for the equal destination slots. A bank relay
processes each slot separately, including the slot's own peak cap.
-/

noncomputable section

namespace Networks.Gap.AugLower

open Letters Letters.Channel MeasureTheory ProbabilityTheory
open scoped Classical RealInnerProductSpace

/-- The receiver extracts one time slot from the full word. -/
def take {l n : ℕ} (e : Fin l ↪ Fin n) : Space n →ₗ[ℝ] Space l where
  toFun x := WithLp.toLp 2 (fun t => x (e t))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A transmitter uses zero outside its own time slot. -/
def put {l n : ℕ} (e : Fin l ↪ Fin n) (x : Space l) : Space n :=
  WithLp.toLp 2 (Function.extend e (fun t => x t) 0)

private theorem put_on {l n : ℕ} (e : Fin l ↪ Fin n) (x : Space l) (t : Fin l) :
    put e x (e t) = x t :=
  e.injective.extend_apply _ _ _

private theorem put_off {l n : ℕ} (e : Fin l ↪ Fin n) (x : Space l) (t : Fin n)
    (h : t ∉ Set.range e) : put e x t = 0 :=
  Function.extend_apply' _ _ _ h

private theorem sum_put {l n : ℕ} (e : Fin l ↪ Fin n) (f : Fin n → ℝ)
    (hf : ∀ t, t ∉ Set.range e → f t = 0) : ∑ t, f t = ∑ t, f (e t) := by
  rw [← Finset.sum_map]
  apply (Finset.sum_subset (Finset.subset_univ _) ?_).symm
  intro t _ ht
  apply hf
  simpa only [Set.mem_range, Finset.mem_map, Finset.mem_univ, true_and] using ht

theorem put_norm_sq {l n : ℕ} (e : Fin l ↪ Fin n) (x : Space l) :
    ‖put e x‖ ^ 2 = ‖x‖ ^ 2 := by
  simp only [Space, EuclideanSpace.real_norm_sq_eq]
  rw [sum_put e _ (fun t ht => by rw [put_off e x t ht, zero_pow (by decide : 2 ≠ 0)])]
  simp only [put_on]

theorem take_gaussian {l n : ℕ} (e : Fin l ↪ Fin n) :
    MeasurePreserving (take e) (stdGaussian (Space n)) (stdGaussian (Space l)) := by
  have hm := (take e).continuous_of_finiteDimensional.measurable
  have hadj (x : Space n) (y : Space l) : ⟪take e x, y⟫ = ⟪x, put e y⟫ := by
    simp only [Space, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [sum_put e _ (fun t ht => by rw [put_off e y t ht, zero_mul])]
    simp only [put_on]
    rfl
  refine ⟨hm, Measure.ext_of_charFun ?_⟩
  funext y
  have he : charFun ((stdGaussian (Space n)).map (take e)) y =
      charFun (stdGaussian (Space n)) (put e y) := by
    rw [charFun_apply, charFun_apply, integral_map hm.aemeasurable (by fun_prop)]
    simp_rw [hadj]
  rw [he, charFun_stdGaussian, charFun_stdGaussian,
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (put_norm_sq e y)]

def slotIndex {k l n : ℕ} (h : k*l ≤ n) (i : Fin k) : Fin l ↪ Fin n where
  toFun t := Fin.castLE h (finProdFinEquiv (i,t))
  inj' := by
    intro x y he
    exact (Prod.mk.inj (finProdFinEquiv.injective (Fin.castLE_injective h he))).2

theorem take_put {k l n : ℕ} (h : k*l ≤ n) (i j : Fin k) (x : Space l) :
    take (slotIndex h i) (put (slotIndex h j) x) = if i = j then x else 0 := by
  by_cases hij : i = j
  · subst j
    simp only [ite_true]
    ext t
    exact put_on _ _ _
  · simp only [hij, ite_false]
    ext t
    apply put_off
    rintro ⟨u, hu⟩
    apply hij
    change Fin.castLE h (finProdFinEquiv (j,u)) = Fin.castLE h (finProdFinEquiv (i,t)) at hu
    exact ((Prod.mk.inj (finProdFinEquiv.injective (Fin.castLE_injective h hu))).1).symm

/-- The transmitter at slot i is the sole contributor in that slot. -/
theorem take_sum_put {ι : Type} [Fintype ι] [DecidableEq ι] {l n : ℕ}
    (h : Fintype.card ι * l ≤ n) (g : ℝ) (x : ι → Space l) (i : ι) :
    take (slotIndex h (Fintype.equivFin ι i))
      (∑ j, g • put (slotIndex h (Fintype.equivFin ι j)) (x j)) = g • x i := by
  rw [map_sum]
  simp only [map_smul, take_put, Equiv.apply_eq_iff_eq, smul_ite, smul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem measurable_put {l n : ℕ} (e : Fin l ↪ Fin n) : Measurable (put e) := by
  apply (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable.comp
  apply Measurable.of_eval
  intro t
  by_cases ht : t ∈ Set.range e
  · obtain ⟨i, rfl⟩ := ht
    simpa only [e.injective.extend_apply, Function.comp_def] using
      ((measurable_pi_apply i).comp
        (MeasurableEquiv.toLp 2 (Fin l → ℝ)).symm.measurable :
        Measurable (fun x : Space l => x i))
  · simpa only [Function.extend_apply' _ _ _ ht, Pi.zero_apply] using
      (measurable_const : Measurable (fun _ : Space l => (0 : ℝ)))

/-- Concatenate transformed equal slots, with zeros on leftover uses. -/
def slotMap {k l n : ℕ} (h : k*l ≤ n) (f : Space l → Space l) (y : Space n) : Space n :=
  put (Fin.castLEEmb h) (packBlock (fun j => f (take (slotIndex h j) y)))

theorem slotMap_measurable {k l n : ℕ} (h : k*l ≤ n) {f : Space l → Space l}
    (hm : Measurable f) : Measurable (slotMap h f) := by
  apply (measurable_put _).comp
  exact measurable_packBlock.comp (Measurable.of_eval fun j =>
    hm.comp (take (slotIndex h j)).continuous_of_finiteDimensional.measurable)

theorem slotMap_peak {k l n : ℕ} (h : k*l ≤ n) {f : Space l → Space l}
    (hp : ∀ x, ‖f x‖ ^ 2 ≤ (l : ℝ)) (y : Space n) :
    ‖slotMap h f y‖ ^ 2 ≤ (n : ℝ) := by
  rw [slotMap, put_norm_sq]
  exact (packBlock_energy _ (fun j => hp (take (slotIndex h j) y))).trans (by exact_mod_cast h)

@[simp] theorem take_slotMap {k l n : ℕ} (h : k*l ≤ n) (f : Space l → Space l)
    (y : Space n) (j : Fin k) :
    take (slotIndex h j) (slotMap h f y) = f (take (slotIndex h j) y) := by
  ext t
  change put (Fin.castLEEmb h) (packBlock _) ((Fin.castLEEmb h) (finProdFinEquiv (j,t))) = _
  rw [put_on, packBlock_apply]

end Networks.Gap.AugLower
