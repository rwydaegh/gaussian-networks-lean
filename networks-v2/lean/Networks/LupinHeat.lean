import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Scalar heat comparison in sprint174/lupin/RESULT §7. The functions below
are real observables. The application to Gaussian mixtures must still
supply their analytic estimates, in particular the replacement inequality
(12). The selection and integration arguments do not require a bound on
the size of the Fisher excess, or a modulus of continuity.
-/

noncomputable section

open Set MeasureTheory

namespace Networks.LupinHeat

/-- Select a heat time using the reciprocal of the shifted tail integral.
The mean value theorem gives coefficient 1 in place of the 2 in §7. -/
theorem select {T L : ℝ} {j : ℝ → ℝ} (hT : 0 < T) (hL : 0 ≤ L)
    (hj : ContinuousOn j (Icc 0 T)) (hj0 : ∀ u ∈ Icc 0 T, 0 ≤ j u) :
    ∃ u ∈ Icc 0 T, L * Real.sqrt (j u) ≤ (∫ y in u..T, j y) + L ^ 2 / T := by
  rcases hL.eq_or_lt with rfl | hL
  · exact ⟨T, ⟨hT.le, le_rfl⟩, by simp⟩
  let g (x : ℝ) := (∫ y in x..T, j y) + L ^ 2 / T
  have hp (x : ℝ) (hx : x ∈ Icc 0 T) : 0 < g x := by
    have hn := intervalIntegral.integral_nonneg (μ := volume) hx.2
      (fun y hy => hj0 y ⟨hx.1.trans hy.1, hy.2⟩)
    exact add_pos_of_nonneg_of_pos hn (by positivity)
  have hc : ContinuousOn g (Icc 0 T) := by
    have hi : IntegrableOn j (uIcc 0 T) volume := by
      rw [uIcc_of_le hT.le]
      exact hj.integrableOn_Icc
    have ht := intervalIntegral.continuousOn_primitive_interval_left hi
    rw [uIcc_of_le hT.le] at ht
    exact ht.add continuousOn_const
  have hd (x : ℝ) (hx : x ∈ Ioo 0 T) : HasDerivAt g (-j x) x := by
    have hi := (hj.mono (Icc_subset_Icc hx.1.le le_rfl)).intervalIntegrable_of_Icc
      (μ := volume) hx.2.le
    have ho : ContinuousOn j (Ioo 0 T) := hj.mono Ioo_subset_Icc_self
    exact (intervalIntegral.integral_hasDerivAt_left hi
      (ho.stronglyMeasurableAtFilter isOpen_Ioo x hx)
      (ho.continuousAt (isOpen_Ioo.mem_nhds hx))).add_const _
  have hinv (x : ℝ) (hx : x ∈ Ioo 0 T) :
      HasDerivAt (fun y => (g y)⁻¹) (j x / g x ^ 2) x := by
    have hi := (hd x hx).inv (hp x (Ioo_subset_Icc_self hx)).ne'
    rw [neg_neg] at hi
    exact hi
  obtain ⟨u, hu, hs⟩ := exists_hasDerivAt_eq_slope (fun x => (g x)⁻¹)
    (fun x => j x / g x ^ 2) hT (hc.inv₀ fun x hx => (hp x hx).ne') hinv
  have hu' := Ioo_subset_Icc_self hu
  have hbound : j u / g u ^ 2 ≤ 1 / L ^ 2 := by
    rw [hs, sub_zero]
    calc
      _ ≤ (g T)⁻¹ / T := div_le_div_of_nonneg_right
        (sub_le_self _ (inv_nonneg.mpr (hp 0 ⟨le_rfl, hT.le⟩).le)) hT.le
      _ = 1 / L ^ 2 := by
        simp only [g, intervalIntegral.integral_same, zero_add]
        field_simp
  refine ⟨u, hu', le_of_sq_le_sq ?_ (hp u hu').le⟩
  rw [mul_pow, Real.sq_sqrt (hj0 u hu'), mul_comm]
  simpa only [one_mul] using
    (div_le_div_iff₀ (pow_pos (hp u hu') 2) (pow_pos hL 2)).mp hbound

/-- Choose the replacement tolerance before the channel parameter t or
the dependence price K. It can be decreased further without changing η. -/
theorem tolerance {θ η : ℝ} (hθ : 0 < θ) (hη : 0 < η) :
    ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b : ℝ, 0 ≤ b → b ≤ b₀ → b + 2 * b ^ 2 / θ ≤ η := by
  refine ⟨min (η / 2) (θ / 2), by positivity, ?_⟩
  intro b hb h
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp h
  have h₃ : 2 * b ^ 2 / θ ≤ b := by
    rw [div_le_iff₀ hθ]
    nlinarith only [mul_le_mul_of_nonneg_left h₂ hb]
  linarith only [h₁,h₃]

/-- Price of dependence after absorbing the square-root terms. -/
def heatPrice (θ t K : ℝ) : ℝ := K + 2 * K ^ 2 / (θ * t)

/-- Equation (15) from (12), with one dependence price for all nonnegative
deficits F, total correlations D and admissible heat profiles. -/
theorem replace {θ t b η K F D : ℝ} {j V U : ℝ → ℝ}
    (hθ : 0 < θ) (ht : 0 < t) (hb : 0 ≤ b) (hK : 0 ≤ K) (hF : 0 ≤ F) (hD : 0 ≤ D)
    (hsmall : b + 2 * b ^ 2 / θ ≤ η)
    (hj : ContinuousOn j (Icc 0 (θ*t))) (hj0 : ∀ u ∈ Icc 0 (θ*t), 0 ≤ j u)
    (hrep : ∀ u ∈ Icc 0 (θ*t), V u - U u ≤
      b * F + K * D + b * Real.sqrt (t * j u * F) + K * Real.sqrt (j u * D)) :
    ∃ u ∈ Icc 0 (θ*t), V u - U u ≤
      η * F + heatPrice θ t K * D + ∫ y in u..θ*t, j y := by
  let L := b * Real.sqrt (t*F) + K * Real.sqrt D
  have hT := mul_pos hθ ht
  obtain ⟨u,hu,hs⟩ := select hT (show 0 ≤ L by unfold L; positivity) hj hj0
  have hr := hrep u hu
  rw [show t * j u * F = t * F * j u by ring, mul_comm (j u) D,
    Real.sqrt_mul (mul_nonneg ht.le hF), Real.sqrt_mul hD] at hr
  have he : L ^ 2 ≤ 2 * b ^ 2 * (t * F) + 2 * K ^ 2 * D := by
    have hx := sq_nonneg (b * Real.sqrt (t*F) - K * Real.sqrt D)
    rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg ht.le hF),
      Real.sq_sqrt hD] at hx
    unfold L
    rw [add_sq, mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg ht.le hF), Real.sq_sqrt hD]
    linarith only [hx]
  have hc : L ^ 2 / (θ*t) ≤ 2 * b ^ 2 / θ * F + 2 * K ^ 2 / (θ*t) * D := by
    apply (div_le_div_of_nonneg_right he hT.le).trans_eq
    field_simp
  refine ⟨u,hu,?_⟩
  unfold L at hs
  unfold heatPrice
  linarith only [hr, hs.trans (add_le_add_right hc _), mul_le_mul_of_nonneg_right hsmall hF]

/-- Doubled entropies and the four log determinants in (17). The curves
V and U subtract the same moving log determinant. The curve P subtracts
the reference log determinant on the segment from unit noise to the
terminal noise of U. The scalar price is the trace cost at the vertex. -/
structure Vertex where
  hV : ℝ
  hW : ℝ
  hY : ℝ
  hN : ℝ
  logV : ℝ
  logW : ℝ
  logY : ℝ
  logN : ℝ
  price : ℝ
  d : ℝ
  e : ℝ
  w : ℝ
  V : ℝ → ℝ
  U : ℝ → ℝ
  P : ℝ → ℝ
  j : ℝ → ℝ

def Vertex.score (x : Vertex) := x.hV - x.hN + x.hY - x.hW - x.price

def Vertex.gaussian (x : Vertex) := x.logV - x.logN + x.logY - x.logW - x.price

/-- Endpoints, regularity, and the derivative identity for U. -/
structure Paths (x : Vertex) (θ t : ℝ) : Prop where
  V0 : x.V 0 = x.hV - x.logV
  P0 : x.P 0 = x.hW - x.logW
  join : x.P 1 = x.U (θ*t)
  w0 : 0 ≤ x.w
  jcont : ContinuousOn x.j (Icc 0 (θ*t))
  jnonneg : ∀ u ∈ Icc 0 (θ*t), 0 ≤ x.j u
  Ucont : ContinuousOn x.U (Icc 0 (θ*t))
  Uder : ∀ u ∈ Ioo 0 (θ*t), HasDerivAt x.U (x.j u) u
  Vcont : ContinuousOn x.V (Icc 0 (θ*t))
  Vdiff : ∀ u ∈ Ioo 0 (θ*t), DifferentiableAt ℝ x.V u
  Pcont : ContinuousOn x.P (Icc 0 1)
  Pdiff : ∀ u ∈ Ioo 0 1, DifferentiableAt ℝ x.P u

variable {θ t b η K F D c C ξ σ B : ℝ}

private theorem joinPaths {x : Vertex} {u A H P : ℝ}
    (h : Paths x θ t) (hT : θ*t ≤ 1) (hu : u ∈ Icc 0 (θ*t)) (hn : 0 ≤ H)
    (hr : x.V u - x.U u ≤ A + ∫ y in u..θ*t, x.j y)
    (vlow : ∀ y ∈ Ioo 0 (θ*t), -H ≤ deriv x.V y)
    (pupp : ∀ y ∈ Ioo 0 1, deriv x.P y ≤ P) :
    x.hV - x.hW ≤ x.logV - x.logW + A + H + P := by
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.2
    (h.Ucont.mono (Icc_subset_Icc hu.1 le_rfl))
    (fun y hy => h.Uder y ⟨hu.1.trans_lt hy.1, hy.2⟩)
    ((h.jcont.mono (Icc_subset_Icc hu.1 le_rfl)).intervalIntegrable_of_Icc hu.2)
  rw [hi] at hr
  have hv : x.V 0 - x.V u ≤ H := by
    rcases hu.1.eq_or_lt with he | hp
    · rw [← he, sub_self]
      exact hn
    obtain ⟨y,hy,hs⟩ := exists_hasDerivAt_eq_slope x.V (deriv x.V) hp
      (h.Vcont.mono (Icc_subset_Icc le_rfl hu.2))
      (fun z hz => (h.Vdiff z ⟨hz.1, hz.2.trans_le hu.2⟩).hasDerivAt)
    have hlow := vlow y ⟨hy.1, hy.2.trans_le hu.2⟩
    rw [hs, sub_zero, le_div_iff₀ hp] at hlow
    linarith only [hlow, mul_le_mul_of_nonneg_left (hu.2.trans hT) hn]
  obtain ⟨z,hz,hs⟩ := exists_hasDerivAt_eq_slope x.P (deriv x.P) zero_lt_one
    h.Pcont (fun y hy => (h.Pdiff y hy).hasDerivAt)
  have hp := pupp z hz
  rw [hs, sub_zero, div_one, h.join, h.P0] at hp
  rw [h.V0] at hv
  linarith only [hr,hv,hp]

/-- Scalar inputs from (12), de Bruijn, the inverse trace tangent and
the capped log-Sobolev estimate. The two derivative inequalities are
local. Neither includes an integrated comparison of the endpoints. -/
structure Heat (x : Vertex) (θ t b η K F D c C : ℝ) : Prop
    extends Paths x θ t where
  replacement : ∀ u ∈ Icc 0 (θ*t), x.V u - x.U u ≤
    b * F + K * D + b * Real.sqrt (t * x.j u * F) + K * Real.sqrt (x.j u * D)
  Vlower : ∀ u ∈ Ioo 0 (θ*t),
    -(C * t * x.w + η * F + K * D) ≤ deriv x.V u
  Pupper : ∀ u ∈ Ioo 0 1, deriv x.P u ≤ -(c * t * x.e) + C * t * x.w

/-- Equation (16). The dependence coefficient is uniform in the law.
The two derivative error terms contribute at most 2 C t w in total. -/
theorem retained {x : Vertex} (hθ : 0 < θ) (ht : 0 < t) (hT : θ*t ≤ 1)
    (hb : 0 ≤ b) (hK : 0 ≤ K) (hF : 0 ≤ F) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hsmall : b + 2 * b ^ 2 / θ ≤ η) (h : Heat x θ t b η K F D c C) :
    x.hV - x.hW ≤ x.logV - x.logW - c * t * x.e + 2 * C * t * x.w +
      2 * η * F + (heatPrice θ t K + K) * D := by
  obtain ⟨u,hu,hr⟩ := replace hθ ht hb hK hF hD hsmall h.jcont h.jnonneg h.replacement
  have hη : 0 ≤ η := le_trans (by positivity) hsmall
  have hw := h.w0
  have hn : 0 ≤ C * t * x.w + η * F + K * D := by positivity
  have hp := joinPaths h.toPaths hT hu hn hr h.Vlower h.Pupper
  linarith only [hp]

/-- Additional one-observation inputs, with the factor 2 on d from
the doubled entropy convention. The covariance correction for N
has already been dropped with its favorable sign. -/
structure Estimates (x : Vertex) (θ t b η K F D c C ξ σ B : ℝ) : Prop
    extends Heat x θ t b η K F D c C where
  d0 : 0 ≤ x.d
  e0 : 0 ≤ x.e
  noise : x.logN - C * (t + ξ + σ ^ 2) * B - K * D ≤ x.hN
  output : x.hY ≤ x.logY - 2 * x.d + η * F + K * D

/-- Equation (17), with explicit graph size and prices. Each heat time
is selected separately. B and F are common to the class. The graph
size m is independent of the word length. -/
theorem comparison {ι : Type*} [Fintype ι] {X : ι → Vertex}
    (hθ : 0 < θ) (ht : 0 < t) (hT : θ*t ≤ 1) (hξ : 0 ≤ ξ)
    (hb : 0 ≤ b) (hK : 0 ≤ K) (hF : 0 ≤ F) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hc : c ≤ 2) (hsmall : b + 2 * b ^ 2 / θ ≤ η)
    (hB : B = ∑ i, ((X i).d + t * (X i).e + (X i).w))
    (h : ∀ i, Estimates (X i) θ t b η K F D c C ξ σ B) :
    let m : ℝ := Fintype.card ι
    ∑ i, (X i).score ≤ (∑ i, (X i).gaussian) - c * (∑ i, ((X i).d + t * (X i).e)) +
      (m + 2) * C * (t + ξ + σ ^ 2) * B + 3 * m * η * F +
      m * (heatPrice θ t K + 3 * K) * D := by
  let R := C * (t + ξ + σ ^ 2) * B + 3 * η * F + (heatPrice θ t K + 3 * K) * D
  have hi (i : ι) : (X i).score ≤ (X i).gaussian - c * ((X i).d + t * (X i).e) +
      (2 * C * t) * (X i).w + R := by
    have hh := h i
    have hv := retained hθ ht hT hb hK hF hD hC hsmall hh.toHeat
    unfold Vertex.score Vertex.gaussian R
    linarith only [hv, hh.noise, hh.output, mul_le_mul_of_nonneg_right hc hh.d0]
  have hw : (∑ i, (X i).w) ≤ B := by
    rw [hB]
    exact Finset.sum_le_sum fun i _ =>
      le_add_of_nonneg_left (add_nonneg (h i).d0 (mul_nonneg ht.le (h i).e0))
  have hB0 := (Finset.sum_nonneg (s := Finset.univ) (fun i _ => (h i).w0)).trans hw
  have hw' := mul_le_mul_of_nonneg_left hw (show 0 ≤ 2 * C * t by positivity)
  have he := mul_nonneg (show 0 ≤ 2 * C * B by positivity) (add_nonneg hξ (sq_nonneg σ))
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ] at hs
  unfold R at hs
  dsimp only
  linarith only [hs, hw', he]

/-! ## Local version for capacities/sections/heat.tex

The draft uses F⋆ = F + D/σ² and the same two short heat paths.
The reciprocal argument gives the same coefficient as the draft's
weighted average, with no interchange of integrals.
-/

variable {ε A : ℝ}

/-- The local analytic assumptions of the draft. Here B is the
neighborhood budget B₀ and D is its total correlation. The last
segment uses the absolute Sobolev constant A. All other errors
use C, which can depend on the degree bound. -/
structure Local (x : Vertex) (θ t ε ξ σ C A B F D : ℝ) : Prop
    extends Paths x θ t where
  d0 : 0 ≤ x.d
  D0 : 0 ≤ D
  wB : x.w ≤ B
  BF : B ≤ F
  replacement : ∀ u ∈ Icc 0 (θ*t), x.V u - x.U u ≤
    C * (ε * (F + D / σ^2) + Real.sqrt (ε * t * (F + D / σ^2) * x.j u))
  Vlower : ∀ u ∈ Ioo 0 (θ*t), -(C * ε * (F + D / σ^2)) ≤ deriv x.V u
  segment : ∀ u ∈ Ioo 0 1, ∃ J : ℝ, 0 ≤ J ∧
    deriv x.P u ≤ -(33 / 100) * t * J ∧ x.e ≤ A * (J + x.w)
  noise : x.logN - C * ((t + ξ) * B + D) ≤ x.hN
  output : x.hY ≤ x.logY - 2 * x.d + C * ε * (F + D / σ^2)

/-- Equation replacement-end, including the path loss from the capped
relative Fisher estimate. -/
theorem localRetained {x : Vertex} (hθ : 0 < θ) (ht : 0 < t) (hT : θ*t ≤ 1)
    (htε : t ≤ ε) (hC : 0 ≤ C) (hc : 0 ≤ c) (hcA : c * A ≤ 33 / 100)
    (h : Local x θ t ε ξ σ C A B F D) :
    x.hV - x.hW ≤ x.logV - x.logW - c * t * x.e +
      (2*C + C^2 / θ + 1) * ε * (F + D / σ^2) := by
  let G := F + D / σ^2
  have hw := h.w0
  have hwG : x.w ≤ G := (h.wB.trans h.BF).trans
    (le_add_of_nonneg_right (div_nonneg h.D0 (sq_nonneg _)))
  have hG := hw.trans hwG
  have hε := ht.trans_le htε
  have hsel := select (mul_pos hθ ht)
    (show 0 ≤ C * Real.sqrt (ε * t * G) by positivity) h.jcont h.jnonneg
  obtain ⟨u,hu,hs⟩ := hsel
  have he : (C * Real.sqrt (ε * t * G)) ^ 2 / (θ*t) = C^2 / θ * ε * G := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
  rw [he] at hs
  have hr : x.V u - x.U u ≤ (C + C^2 / θ) * ε * G + ∫ y in u..θ*t, x.j y := by
    have hu' : x.V u - x.U u ≤ C * (ε * G + Real.sqrt (ε * t * G * x.j u)) :=
      h.replacement u hu
    rw [Real.sqrt_mul (show 0 ≤ ε * t * G by positivity)] at hu'
    linarith only [hs, hu']
  have hp (z : ℝ) (hz : z ∈ Ioo 0 1) : deriv x.P z ≤ -(c * t * x.e) + ε * G := by
    obtain ⟨J,hJ,hp,he⟩ := h.segment z hz
    have h₁ := mul_le_mul_of_nonneg_left he (mul_nonneg hc ht.le)
    have h₂ := mul_le_mul_of_nonneg_right hcA
      (mul_nonneg ht.le (add_nonneg hJ hw))
    have h₃ := mul_le_mul htε hwG hw hε.le
    linarith only [hp,h₁,h₂,h₃,mul_nonneg ht.le hw]
  have hjoin := joinPaths h.toPaths hT hu (show 0 ≤ C * ε * G by positivity) hr h.Vlower hp
  change x.hV - x.hW ≤ x.logV - x.logW - c * t * x.e + (2*C + C^2 / θ + 1) * ε * G
  linarith only [hjoin]

/-- Coefficient on the local error budget, uniform in the channel
parameters, number of vertices and block dimension. -/
def localCost (θ C : ℝ) : ℝ := 5*C + C^2 / θ + 1

/-- Equation heat-score in capacities/sections/heat.tex. The overlap
bound hlocal is the total correlation part of equation heat-local.
No factor depending on the total number of vertices appears. -/
theorem heatScore {ι : Type*} [Fintype ι] {X : ι → Vertex} {B F D : ι → ℝ}
    {Δ TC : ℝ} (hθ : 0 < θ) (ht : 0 < t) (hT : θ*t ≤ 1) (htε : t ≤ ε)
    (hξε : ξ ≤ ε) (hε1 : ε ≤ 1) (hσ0 : 0 < σ) (hσ : σ ^ 2 ≤ 1)
    (hC : 0 ≤ C) (hc : 0 ≤ c) (hc2 : c ≤ 2) (hcA : c * A ≤ 33 / 100)
    (hlocal : ∑ i, D i ≤ (Δ + 1) * TC)
    (h : ∀ i, Local (X i) θ t ε ξ σ C A (B i) (F i) (D i)) :
    ∑ i, (X i).score ≤ (∑ i, (X i).gaussian) - c * (∑ i, ((X i).d + t * (X i).e)) +
      localCost θ C * ε * (∑ i, F i) + (localCost θ C + C) * (Δ + 1) * TC / σ^2 := by
  have hε := ht.trans_le htε
  have hM : 0 ≤ localCost θ C := by unfold localCost; positivity
  have hi (i : ι) : (X i).score ≤ (X i).gaussian - c * ((X i).d + t * (X i).e) +
      (localCost θ C * ε) * F i + (localCost θ C + C) * (D i / σ^2) := by
    have hh := h i
    have hv := localRetained hθ ht hT htε hC hc hcA hh
    have hB := hh.w0.trans hh.wB
    have h₁ := mul_le_mul (add_le_add htε hξε) hh.BF hB (add_nonneg hε.le hε.le)
    have h₂ := mul_le_mul_of_nonneg_left h₁ hC
    have hD := hh.D0
    have hd : D i ≤ D i / σ^2 := by
      rw [le_div_iff₀ (pow_pos hσ0 2)]
      exact mul_le_of_le_one_right hD hσ
    have h₃ := mul_le_mul_of_nonneg_left hd hC
    have h₄ := mul_le_mul_of_nonneg_left hε1
      (mul_nonneg hM (div_nonneg hD (sq_nonneg σ)))
    unfold Vertex.score Vertex.gaussian localCost
    unfold localCost at h₄
    linarith only [hv, hh.output, hh.noise, h₂, h₃, h₄,
      mul_le_mul_of_nonneg_right hc2 hh.d0, mul_nonneg (mul_nonneg hC hε.le)
        (div_nonneg hD (sq_nonneg σ))]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div] at hs
  refine hs.trans (add_le_add le_rfl ?_)
  rw [← mul_div_assoc, mul_assoc (localCost θ C + C) (Δ+1)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hlocal (add_nonneg hM hC)) (sq_nonneg _)

end Networks.LupinHeat
