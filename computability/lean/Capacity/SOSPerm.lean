import Capacity.SOSAlgebra
import Capacity.Ports

/-! Transfer from the displacement gap on a transitive permutation representation
to the mean-subtracted gap for matrix-valued functions on port fibres. -/

namespace Capacity.SOSPerm

open Capacity.SpectralGap Capacity.SOSGap
open scoped BigOperators InnerProductSpace Matrix.Norms.Frobenius

noncomputable section

variable {G V : Type*} [Group G] [Fintype V]

/-- Every invariant scalar function of a transitive permutation action is constant. -/
theorem invariant_apply_eq (φ : G →* Equiv.Perm V)
    (htrans : ∀ u v : V, ∃ g : G, φ g u = v)
    (y : EuclideanSpace ℝ V) (hy : ∀ g : G, (permutation.comp φ) g y = y)
    (u v : V) : y u = y v := by
  obtain ⟨g, hg⟩ := htrans u v
  have h := congrArg (fun z : EuclideanSpace ℝ V => z v) (hy g)
  change y ((φ g).symm v) = y v at h
  rw [← hg, Equiv.symm_apply_apply] at h
  simpa only [hg] using h

/-- A displacement bound on the complement of the invariants gives the scalar
inequality after subtracting the arithmetic mean. -/
theorem scalar_gap_of_displacement (S : Finset G) (φ : G →* Equiv.Perm V)
    (htrans : ∀ u v : V, ∃ g : G, φ g u = v) (κ : ℝ)
    (hgap : ∀ z : EuclideanSpace ℝ V,
      (∀ y : EuclideanSpace ℝ V, (∀ g : G, (permutation.comp φ) g y = y) →
        ⟪y, z⟫_ℝ = 0) →
      κ * ‖z‖ ^ 2 ≤ ∑ s ∈ S, ‖z - (permutation.comp φ) s z‖ ^ 2)
    (f : V → ℝ) :
    κ * (∑ u, (f u - (Fintype.card V : ℝ)⁻¹ * ∑ v, f v) ^ 2) ≤
      ∑ s ∈ S, ∑ u, (f u - f (φ s u)) ^ 2 := by
  classical
  by_cases hV : Nonempty V
  · let := hV
    let m : ℝ := (Fintype.card V : ℝ)⁻¹ * ∑ v, f v
    let z : EuclideanSpace ℝ V := WithLp.toLp 2 fun u => f u - m
    have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hsum : ∑ u : V, z u = 0 := by
      change ∑ u : V, (f u - m) = 0
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, m,
        ← mul_assoc, mul_inv_cancel₀ hcard, one_mul, sub_self]
    have hz : ∀ y : EuclideanSpace ℝ V, (∀ g : G, (permutation.comp φ) g y = y) →
        ⟪y, z⟫_ℝ = 0 := by
      intro y hy
      let v : V := Classical.choice hV
      rw [PiLp.inner_apply]
      simp_rw [invariant_apply_eq φ htrans y hy _ v, RCLike.inner_apply, conj_trivial]
      rw [← Finset.sum_mul, hsum, zero_mul]
    have h := hgap z hz
    rw [EuclideanSpace.real_norm_sq_eq] at h
    convert h using 1
    apply Finset.sum_congr rfl
    intro s _
    rw [EuclideanSpace.real_norm_sq_eq]
    change (∑ u : V, (f u - f (φ s u)) ^ 2) =
      ∑ u : V, (f u - m - (f ((φ s).symm u) - m)) ^ 2
    rw [← Equiv.sum_comp (φ s) (fun u => (f u - m - (f ((φ s).symm u) - m)) ^ 2)]
    simp only [Equiv.symm_apply_apply, sub_sub_sub_cancel_right]
    apply Finset.sum_congr rfl
    intro u _
    rw [← neg_sub, neg_sq]
  · let : IsEmpty V := not_nonempty_iff.mp hV
    simp

private theorem frobenius_norm_sq {K : Type*} [Fintype K] (M : Matrix K K ℝ) :
    ‖M‖ ^ 2 = ∑ i, ∑ j, (M i j) ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs]
  · positivity

/-- A scalar displacement estimate on each transitive fibre gives the same
estimate for all matrix block sizes. The edge labels index the original generators. -/
theorem spectralGap_of_displacement
    {X J : Type*} {U : X → Type*} [∀ x, Fintype (U x)] [Fintype J]
    (S : Finset G) (e : J ≃ ↥S) (φ : ∀ x, G →* Equiv.Perm (U x))
    (htrans : ∀ x (u v : U x), ∃ g : G, φ x g u = v)
    (K : Type*) [Fintype K] (κ : ℝ)
    (hgap : ∀ (x : X) (z : EuclideanSpace ℝ (U x)),
      (∀ y : EuclideanSpace ℝ (U x), (∀ g : G, (permutation.comp (φ x)) g y = y) →
        ⟪y, z⟫_ℝ = 0) →
      κ * ‖z‖ ^ 2 ≤ ∑ s ∈ S, ‖z - (permutation.comp (φ x)) s z‖ ^ 2) :
    Capacity.Ports.SpectralGap K (fun s : J => fun x u => φ x (e s).1 u) κ := by
  classical
  intro x f
  let m := Capacity.Ports.mean f
  have hmean (i j : K) :
      m i j = (Fintype.card (U x) : ℝ)⁻¹ * ∑ u, f u i j := by
    simp [m, Capacity.Ports.mean, Matrix.smul_apply, Matrix.sum_apply]
  have hentry (i j : K) : κ * (∑ u, (f u i j - m i j) ^ 2) ≤
      ∑ s : J, ∑ u, (f u i j - f (φ x (e s).1 u) i j) ^ 2 := by
    rw [hmean, Equiv.sum_comp e (fun s : ↥S => ∑ u,
      (f u i j - f (φ x s.1 u) i j) ^ 2),
      Finset.sum_coe_sort S (fun s : G => ∑ u, (f u i j - f (φ x s u) i j) ^ 2)]
    exact scalar_gap_of_displacement S (φ x) (htrans x) κ (hgap x) (fun u => f u i j)
  calc
    _ = ∑ u, ∑ i, ∑ j, κ * (f u i j - m i j) ^ 2 := by
      simp only [frobenius_norm_sq, Finset.mul_sum, Matrix.sub_apply, m]
    _ = ∑ i, ∑ j, κ * (∑ u, (f u i j - m i j) ^ 2) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ ≤ ∑ i, ∑ j, ∑ s : J, ∑ u, (f u i j - f (φ x (e s).1 u) i j) ^ 2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
    _ = ∑ s : J, ∑ u, ∑ i, ∑ j, (f u i j - f (φ x (e s).1 u) i j) ^ 2 := by
      let d (ij : K × K) (su : J × U x) :=
        (f su.2 ij.1 ij.2 - f (φ x (e su.1).1 su.2) ij.1 ij.2) ^ 2
      calc
        _ = ∑ ij : K × K, ∑ su : J × U x, d ij su := by
          simp only [Fintype.sum_prod_type, d]
        _ = ∑ su : J × U x, ∑ ij : K × K, d ij su := Finset.sum_comm
        _ = _ := by simp only [Fintype.sum_prod_type, d]
    _ = _ := by simp only [frobenius_norm_sq, Matrix.sub_apply]

/-- A function fixed by the generators is constant when their subgroup acts
transitively. -/
theorem invariant_of_generators (S : Finset G) (φ : G →* Equiv.Perm V)
    (htrans : ∀ u v : V, ∃ g ∈ Subgroup.closure (S : Set G), φ g u = v)
    (y : EuclideanSpace ℝ V) (hy : ∀ s ∈ S, (permutation.comp φ) s y = y)
    (g : G) : (permutation.comp φ) g y = y := by
  let H := Subgroup.closure (S : Set G)
  have hfixed (a : G) (ha : a ∈ H) : (permutation.comp φ) a y = y := by
    induction ha using Subgroup.closure_induction with
    | mem a ha => exact hy a ha
    | one => simp
    | mul a b _ _ ha hb =>
      rw [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply, hb, ha]
    | inv a _ ha =>
      rw [map_inv, LinearIsometryEquiv.coe_inv, ← ha, ((permutation.comp φ) a).symm_apply_apply, ha]
  have htransH (u v : V) : ∃ a : H, (φ.comp H.subtype) a u = v := by
    obtain ⟨a, ha, huv⟩ := htrans u v
    exact ⟨⟨a, ha⟩, huv⟩
  ext u
  change y ((φ g).symm u) = y u
  exact invariant_apply_eq (φ.comp H.subtype) htransH y (fun a => hfixed a.1 a.2) _ _

omit [Fintype V] in
/-- Transitivity of a quotient action lifts to the subgroup generated by the
original generators when their images generate the quotient. -/
theorem transitive_closure_of_image
    {Q : Type*} [Group Q] (S : Finset G) (q : G →* Q)
    (hgen : Subgroup.closure (q '' (S : Set G)) = ⊤)
    (ψ : Q →* Equiv.Perm V) (htrans : ∀ u v : V, ∃ a : Q, ψ a u = v)
    (u v : V) : ∃ g ∈ Subgroup.closure (S : Set G), (ψ.comp q) g u = v := by
  obtain ⟨a, ha⟩ := htrans u v
  obtain ⟨g, hg, hga⟩ := Subgroup.mem_map.mp (show
      a ∈ (Subgroup.closure (S : Set G)).map q by
        rw [MonoidHom.map_closure, hgen]
        trivial)
  exact ⟨g, hg, by simpa only [MonoidHom.comp_apply, hga] using ha⟩

/-- The quadratic certificate gives the port spectral gap as long as the
generators' subgroup acts transitively on each fibre. -/
theorem spectralGap_of_quadratic_certificate
    {X J : Type*} {U : X → Type*} [∀ x, Fintype (U x)] [Fintype J]
    (S : Finset G) (e : J ≃ ↥S) (φ : ∀ x, G →* Equiv.Perm (U x))
    (htrans : ∀ x (u v : U x), ∃ g ∈ Subgroup.closure (S : Set G), φ x g u = v)
    (K : Type*) [Fintype K] (κ ε : ℝ) (hκε : κ ≤ 2 * ε)
    (hS : ∀ s ∈ S, s⁻¹ ∈ S)
    (hcert : ∀ (x : X) (z : EuclideanSpace ℝ (U x)),
      ε * ⟪laplacian (permutation.comp (φ x)) S z, z⟫_ℝ ≤
        ⟪laplacian (permutation.comp (φ x)) S
          (laplacian (permutation.comp (φ x)) S z), z⟫_ℝ) :
    Capacity.Ports.SpectralGap K (fun s : J => fun x u => φ x (e s).1 u) κ := by
  have htransG (x : X) (u v : U x) : ∃ g : G, φ x g u = v := by
    obtain ⟨g, _, hg⟩ := htrans x u v
    exact ⟨g, hg⟩
  apply spectralGap_of_displacement S e φ htransG K κ
  intro x z hz
  let ρ := permutation.comp (φ x)
  have hzker : z ∈ (laplacian ρ S).kerᗮ := by
    apply ((laplacian ρ S).ker.mem_orthogonal z).mpr
    intro y hy
    exact hz y (invariant_of_generators S (φ x) (htrans x) y
      ((mem_ker_laplacian_iff ρ S y).mp hy))
  change κ * ‖z‖ ^ 2 ≤ ∑ s ∈ S, ‖z - ρ s z‖ ^ 2
  rw [sum_displacement_sq]
  have h := inner_lower_of_certificate (laplacian ρ S) (laplacian_isSymmetric ρ S hS)
    (laplacian_nonneg ρ S) ε (hcert x) z hzker
  calc
    _ ≤ (2 * ε) * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_right hκε (sq_nonneg _)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h (by norm_num)

/-- The evaluated sum-of-squares certificate gives the port spectral gap. -/
theorem spectralGap_of_evaluationIdentity
    {X J ι κ : Type*} {U : X → Type*} [∀ x, Fintype (U x)] [Fintype J]
    (S : Finset G) (e : J ≃ ↥S) (φ : ∀ x, G →* Equiv.Perm (U x))
    (htrans : ∀ x (u v : U x), ∃ g : G, φ x g u = v)
    (K : Type*) [Fintype K]
    (hS : ∀ s ∈ S, s⁻¹ ∈ S) (hpair : ∀ s ∈ S, s⁻¹ ≠ s)
    (T : Finset ι) (g : ι → G) (c : ι → ℝ)
    (hword : ∀ i ∈ T, ∃ w : List G, w.prod = g i ∧ w.length ≤ 4 ∧ ∀ s ∈ w, s ∈ S)
    (haug : ∑ i ∈ T, c i = 0) (hnorm : ∑ i ∈ T, |c i| ≤ (9 / 400 : ℝ))
    (W : Finset κ) (v : ∀ x, κ → EuclideanSpace ℝ (U x) → EuclideanSpace ℝ (U x))
    (hcert : ∀ x, EvaluationIdentity (permutation.comp (φ x)) S T g c W (v x))
    (hgen : Subgroup.closure (S : Set G) = ⊤) :
    Capacity.Ports.SpectralGap K (fun s : J => fun x u => φ x (e s).1 u) (1 / 3) :=
  spectralGap_of_displacement S e φ htrans K (1 / 3) fun x =>
    displacement_gap_on_complement (permutation.comp (φ x)) S hS hpair
      T g c hword haug hnorm W (v x) (hcert x) hgen

/-- The rational group-algebra certificate gives a port gap of one third on
every transitive fibre of the generated subgroup. -/
theorem spectralGap_of_algebraic_certificate
    {X J I : Type*} {U : X → Type*} [∀ x, Fintype (U x)] [Fintype J]
    (S : Finset G) (e : J ≃ ↥S) (φ : ∀ x, G →* Equiv.Perm (U x))
    (htrans : ∀ x (u v : U x), ∃ g ∈ Subgroup.closure (S : Set G), φ x g u = v)
    (K : Type*) [Fintype K]
    (hS : ∀ s ∈ S, s⁻¹ ∈ S) (hpair : ∀ s ∈ S, s⁻¹ ≠ s)
    (W : Finset I) (q : I → MonoidAlgebra ℚ G) (r : MonoidAlgebra ℚ G)
    (hcert : Capacity.SOSAlgebra.Certificate S (561 / 2000) W q r)
    (hword : ∀ g ∈ r.coeff.support, ∃ w : List G, w.prod = g ∧ w.length ≤ 4 ∧ ∀ s ∈ w, s ∈ S)
    (haug : ∑ g ∈ r.coeff.support, r.coeff g = 0)
    (hnorm : ∑ g ∈ r.coeff.support, |r.coeff g| ≤ (9 / 400 : ℚ)) :
    Capacity.Ports.SpectralGap K (fun s : J => fun x u => φ x (e s).1 u) (1 / 3) :=
  spectralGap_of_quadratic_certificate S e φ htrans K (1 / 3) (381 / 2000) (by norm_num) hS
    (fun x => Capacity.SOSAlgebra.quadratic_certificate (permutation.comp (φ x)) S
      hS hpair W q r hcert hword haug hnorm)

end
end Capacity.SOSPerm
