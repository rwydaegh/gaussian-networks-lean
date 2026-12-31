import Capacity.EncodeBlocks
import Capacity.Ties
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! The labeled sites and coefficients of the signed-edge construction. -/

namespace Capacity.EncodeSites

open Matrix Edge
open scoped Kronecker

noncomputable section

/-- Site zero is the central pair. The Boolean distinguishes a copy from its complement. -/
abbrev Site (J : Type*) := Option J × Bool

variable {J ι : Type*} [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι]

def siteEquiv (J : Type*) [Fintype J] :
    Site J ≃ Fin (2 * (Fintype.card J + 1)) :=
  (Equiv.prodCongr ((Equiv.optionCongr (Fintype.equivFin J)).trans
    (finSuccEquiv (Fintype.card J)).symm) finTwoEquiv.symm).trans
    (finProdFinEquiv.trans (finCongr (Nat.mul_comm _ _)))

private theorem site_index_none (J : Type*) [Fintype J] (b : Bool) :
    (siteEquiv J (none,b)).val = if b then 1 else 0 := by
  cases b <;> simp [siteEquiv, finTwoEquiv]

omit [DecidableEq J] in
private theorem site_index_some (j : J) (b : Bool) :
    (siteEquiv J (some j,b)).val = (if b then 1 else 0) + 2 * ((Fintype.equivFin J j).val + 1) := by
  cases b <;> simp [siteEquiv, finTwoEquiv]

/-- The projections at the labeled sites. -/
def siteTuple (P Y₀ : Matrix ι ι ℝ) (X Y : J → Matrix ι ι ℝ) :
    Site J → Matrix ι ι ℝ
  | (none, false) => P
  | (none, true) => Y₀
  | (some j, false) => X j
  | (some j, true) => Y j

/-- The diagonal block at each site, including the signed-edge field corrections. -/
def field {R : Type*} [Ring R] (U : Matrix ι ι R) (M : J → Matrix ι ι R)
    (positive : J → Bool) : Site J → Matrix ι ι R
  | (none, false) => U + ∑ j, (if positive j then (1 : R) else -1) • (M j * (M j)ᵀ)
  | (none, true) => 0
  | (some j, b) => if b = positive j then -((M j)ᵀ * M j) else 0

/-- The directed list of couplings between the labeled sites. -/
def forward {R : Type*} [Ring R] (μ : R) (M : J → Matrix ι ι R) (positive : J → Bool) :
    Site J → Site J → Matrix ι ι R
  | (none, false), (none, true) => (-μ) • 1
  | (none, true), (some _, false) => (-μ) • 1
  | (some i, false), (some j, true) => if i = j then (-μ) • 1 else 0
  | (none, false), (some j, b) => if b = positive j then -M j else 0
  | _, _ => 0

omit [Fintype ι] in
/-- Every directed coupling belongs above the diagonal in the chosen numbering. -/
theorem forward_zero_of_ge {R : Type*} [Ring R] (μ : R) (M : J → Matrix ι ι R)
    (positive : J → Bool) (s t : Site J) (h : siteEquiv J t ≤ siteEquiv J s) :
    forward μ M positive s t = 0 := by
  obtain ⟨i,a⟩ := s
  obtain ⟨j,b⟩ := t
  change (siteEquiv J (j,b)).val ≤ (siteEquiv J (i,a)).val at h
  cases i <;> cases a <;> cases j <;> cases b <;>
    simp only [forward, site_index_none, site_index_some, Bool.false_eq_true, ite_false, ite_true] at *
  all_goals first | omega | (split <;> first | rfl | (subst_vars; omega))

/-- The corresponding skew block matrix, independent of the numbering of sites. -/
def coupling {R : Type*} [Ring R] (μ : R) (M : J → Matrix ι ι R) (positive : J → Bool)
    (s t : Site J) : Matrix ι ι R :=
  forward μ M positive s t - (forward μ M positive t s)ᵀ

omit [Fintype J] [Fintype ι] in
theorem coupling_swap {R : Type*} [Ring R] (μ : R) (M : J → Matrix ι ι R)
    (positive : J → Bool) (s t : Site J) :
    coupling μ M positive t s = -(coupling μ M positive s t)ᵀ := by
  simp [coupling, transpose_sub, neg_sub]

omit [Fintype J] [Fintype ι] in
@[simp] theorem coupling_self {R : Type*} [Ring R] (μ : R) (M : J → Matrix ι ι R)
    (positive : J → Bool) (s : Site J) : coupling μ M positive s s = 0 := by
  obtain ⟨j,b⟩ := s
  cases j <;> cases b <;> simp [coupling, forward]

omit [DecidableEq J] [DecidableEq ι] [Fintype ι] in
private theorem sum_site {A : Type*} [AddCommMonoid A] (f : Site J → A) :
    ∑ i, f i = f (none, false) + f (none, true) +
      ∑ j, (f (some j, false) + f (some j, true)) := by
  rw [Fintype.sum_prod_type, Fintype.sum_option]
  simp only [Fintype.sum_bool, add_comm]

omit [DecidableEq J] [DecidableEq ι] in
private theorem tau_add' (A B : Matrix ι ι ℝ) : tau (A + B) = tau A + tau B := by
  simp only [tau, trace_add]
  ring

omit [DecidableEq J] [DecidableEq ι] in
private theorem tau_smul' (r : ℝ) (A : Matrix ι ι ℝ) : tau (r • A) = r * tau A := by
  simp [tau, mul_div_assoc]

omit [DecidableEq J] [DecidableEq ι] in
private theorem tau_comm (A B : Matrix ι ι ℝ) : tau (A * B) = tau (B * A) := by
  simp only [tau, trace_mul_comm A B]

omit [DecidableEq J] [DecidableEq ι] in
@[simp] private theorem tau_zero' : tau (0 : Matrix ι ι ℝ) = 0 := by simp [tau]

omit [DecidableEq J] [DecidableEq ι] in
private theorem tau_neg' (A : Matrix ι ι ℝ) : tau (-A) = -tau A := by simp [tau, neg_div]

omit [DecidableEq J] [DecidableEq ι] in
private theorem tau_sum_mul {I : Type*} [Fintype I] (R : I → Matrix ι ι ℝ)
    (P : Matrix ι ι ℝ) :
    tau ((∑ i, R i) * P) = ∑ i, tau (R i * P) := by
  simp only [Finset.sum_mul, tau, Matrix.trace_sum, Finset.sum_div]

omit [DecidableEq J] in
private theorem field_sum (U P Y₀ : Matrix ι ι ℝ) (X Y M : J → Matrix ι ι ℝ)
    (positive : J → Bool) :
    (∑ s, tau (field U M positive s * siteTuple P Y₀ X Y s)) =
      tau (U * P) + ∑ j, (Ties.sign (positive j) * tau (P * M j * (M j)ᵀ) -
        tau (Ties.endpoint (positive j) (X j) (Y j) * (M j)ᵀ * M j)) := by
  rw [sum_site]
  simp only [field, siteTuple, zero_mul, tau_zero', add_zero, add_mul, tau_add', tau_sum_mul,
    Matrix.smul_mul, tau_smul']
  rw [add_assoc, ← Finset.sum_add_distrib]
  apply congrArg (fun z : ℝ => tau (U * P) + z)
  refine Finset.sum_congr rfl fun j _ => ?_
  cases positive j <;> simp only [Ties.endpoint, Bool.false_eq_true, Bool.true_eq_false,
    ite_true, ite_false, neg_mul, zero_mul, tau_zero', tau_neg', add_zero, zero_add]
  all_goals rw [tau_comm (M j * (M j)ᵀ) P, tau_comm ((M j)ᵀ * M j),
    mul_assoc P, mul_assoc]
  all_goals norm_num [Ties.sign, sub_eq_add_neg]

omit [DecidableEq J] [DecidableEq ι] in
@[simp] private theorem edge_zero (P Q : Matrix ι ι ℝ) : edgeSq P 0 Q = 0 := by
  simp [edgeSq, sqNorm, tau]

omit [DecidableEq J] [DecidableEq ι] in
private theorem edge_swap (P Q B : Matrix ι ι ℝ) (hP : Pᵀ = P) (hQ : Qᵀ = Q) :
    edgeSq P (-Bᵀ) Q = edgeSq Q B P := by
  unfold edgeSq sqNorm tau
  have h : P * (-Bᵀ) - (-Bᵀ) * Q = (Q * B - B * P)ᵀ := by
    simp [transpose_mul, hP, hQ, sub_eq_add_neg, add_comm]
  rw [h, transpose_transpose, trace_mul_comm]

omit [Fintype J] [Fintype ι] in
private theorem forward_disjoint (μ : ℝ) (M : J → Matrix ι ι ℝ)
    (positive : J → Bool) (s t : Site J) :
    forward μ M positive s t = 0 ∨ forward μ M positive t s = 0 := by
  obtain ⟨i,a⟩ := s
  obtain ⟨j,b⟩ := t
  cases i <;> cases a <;> cases j <;> cases b <;> simp [forward]

omit [Fintype J] in
private theorem coupled_edge (μ : ℝ) (M : J → Matrix ι ι ℝ)
    (positive : J → Bool) (Q : Site J → Matrix ι ι ℝ) (hQ : ∀ s, (Q s)ᵀ = Q s)
    (s t : Site J) :
    edgeSq (Q s) (coupling μ M positive s t) (Q t) =
      edgeSq (Q s) (forward μ M positive s t) (Q t) +
        edgeSq (Q t) (forward μ M positive t s) (Q s) := by
  rcases forward_disjoint μ M positive s t with h | h
  · simp [coupling, h, edge_swap _ _ _ (hQ s) (hQ t)]
  · simp [coupling, h]

private theorem forward_sum (μ : ℝ) (P Y₀ : Matrix ι ι ℝ)
    (X Y M : J → Matrix ι ι ℝ) (positive : J → Bool) :
    (∑ s, ∑ t, edgeSq (siteTuple P Y₀ X Y s) (forward μ M positive s t)
      (siteTuple P Y₀ X Y t)) =
      edgeSq P ((-μ) • 1) Y₀ +
      ∑ j, (edgeSq Y₀ ((-μ) • 1) (X j) + edgeSq (X j) ((-μ) • 1) (Y j) +
        edgeSq P (-M j) (Ties.endpoint (positive j) (X j) (Y j))) := by
  rw [sum_site]
  simp_rw [sum_site (f := fun t => edgeSq _ (forward μ M positive _ t) _)]
  simp only [forward, siteTuple, edge_zero, add_zero, zero_add, Finset.sum_const_zero]
  have h₁ (j : J) :
      edgeSq P (if false = positive j then -M j else 0) (X j) +
      edgeSq P (if true = positive j then -M j else 0) (Y j) =
        edgeSq P (-M j) (Ties.endpoint (positive j) (X j) (Y j)) := by
    cases positive j <;> simp [Ties.endpoint]
  have h₂ (j : J) :
      (∑ i, edgeSq (X j) (if j = i then (-μ) • 1 else 0) (Y i)) =
        edgeSq (X j) ((-μ) • 1) (Y j) := by
    calc
      _ = ∑ i, if i = j then edgeSq (X j) ((-μ) • 1) (Y i) else 0 := by
        exact Finset.sum_congr rfl fun i _ => by
          by_cases h : i = j
          · subst i
            simp
          · simp [h, Ne.symm h]
      _ = _ := by simp
  simp only [h₁, h₂, Finset.sum_add_distrib]
  ring

/-- The explicit local coefficient matrices give exactly the copy-and-complement score. -/
theorem ordered_score (μ : ℝ) (U P Y₀ : Matrix ι ι ℝ) (X Y M : J → Matrix ι ι ℝ)
    (positive : J → Bool) (hQ : ∀ s, (siteTuple P Y₀ X Y s)ᵀ = siteTuple P Y₀ X Y s) :
    (∑ s, tau (field U M positive s * siteTuple P Y₀ X Y s)) +
      (∑ s, ∑ t, edgeSq (siteTuple P Y₀ X Y s) (coupling μ M positive s t)
        (siteTuple P Y₀ X Y t)) / 2 =
      Ties.sigma μ U P Y₀ X Y M positive := by
  simp_rw [coupled_edge μ M positive _ hQ]
  rw [field_sum]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun s t => edgeSq (siteTuple P Y₀ X Y t)
    (forward μ M positive t s) (siteTuple P Y₀ X Y s)), add_div, add_halves, forward_sum]
  unfold Ties.sigma Ties.signedEdge
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

variable (J) in
/-- The projections in the numbering used by the assembled block matrix. -/
def numberedTuple (P Y₀ : Matrix ι ι ℝ) (X Y : J → Matrix ι ι ℝ) :
    Fin (2 * (Fintype.card J + 1)) → Matrix ι ι ℝ :=
  siteTuple P Y₀ X Y ∘ (siteEquiv J).symm

omit [DecidableEq J] [DecidableEq ι] in
theorem numbered_tuple_projection (P Y₀ : Matrix ι ι ℝ) (X Y : J → Matrix ι ι ℝ)
    (hP : IsProjection P) (hY₀ : IsProjection Y₀) (hX : ∀ j, IsProjection (X j))
    (hY : ∀ j, IsProjection (Y j)) :
    ∀ i, IsProjection (numberedTuple J P Y₀ X Y i) := by
  have h (s : Site J) : IsProjection (siteTuple P Y₀ X Y s) := by
    obtain ⟨j,b⟩ := s
    cases j <;> cases b <;> simp [siteTuple, hP, hY₀, hX, hY]
  exact fun i => h ((siteEquiv J).symm i)

omit [DecidableEq J] [DecidableEq ι] in
theorem numbered_trace (P Y₀ : Matrix ι ι ℝ) (X Y : J → Matrix ι ι ℝ) :
    (∑ i, (numberedTuple J P Y₀ X Y i).trace) =
      P.trace + Y₀.trace + ∑ j, ((X j).trace + (Y j).trace) := by
  rw [← Equiv.sum_comp (siteEquiv J), sum_site]
  simp only [numberedTuple, Function.comp_apply, Equiv.symm_apply_apply, siteTuple]

omit [DecidableEq J] in
theorem numbered_exact_trace (P : Matrix ι ι ℝ) :
    (∑ i, (numberedTuple J P (1 - P) (fun _ => P) (fun _ => 1 - P) i).trace) =
      (2 * (Fintype.card J + 1) * Fintype.card ι : ℕ) / (2 : ℝ) := by
  rw [numbered_trace, Ties.exact_trace]
  push_cast
  ring

omit [DecidableEq J] [DecidableEq ι] [Fintype ι] in
theorem numbered_tuple_surjective :
    Function.Surjective (fun t : Matrix ι ι ℝ × Matrix ι ι ℝ ×
      (J → Matrix ι ι ℝ) × (J → Matrix ι ι ℝ) => numberedTuple J t.1 t.2.1 t.2.2.1 t.2.2.2) := by
  intro Q
  let T (s : Site J) := Q (siteEquiv J s)
  refine ⟨(T (none, false), T (none, true), (fun j => T (some j, false)),
    (fun j => T (some j, true))), ?_⟩
  funext i
  obtain ⟨⟨j,b⟩, rfl⟩ := (siteEquiv J).surjective i
  cases j <;> cases b <;> simp [numberedTuple, siteTuple, T]

variable (g : Capacity.Data (2 * (Fintype.card J + 1))) (k : ℕ)

/-- Reindex the assembled block score to the named-site coefficient matrices. -/
theorem data_ordered_score (μ : ℝ) (U P Y₀ : g.SiteMatrix k)
    (X Y M : J → g.SiteMatrix k) (positive : J → Bool)
    (hR : ∀ s, g.siteBlock k (g.lift k g.R) (siteEquiv J s) (siteEquiv J s) =
      field U M positive s)
    (hK : ∀ s t, g.siteBlock k (g.lift k g.K) (siteEquiv J s) (siteEquiv J t) =
      coupling μ M positive s t)
    (hQ : ∀ s, (siteTuple P Y₀ X Y s)ᵀ = siteTuple P Y₀ X Y s) :
    g.orderedSiteScore k (numberedTuple J P Y₀ X Y) =
      Ties.sigma μ U P Y₀ X Y M positive := by
  let Q := numberedTuple J P Y₀ X Y
  let R (i : Fin (2 * (Fintype.card J + 1))) := tau (g.siteBlock k (g.lift k g.R) i i * Q i)
  let E (i j : Fin (2 * (Fintype.card J + 1))) := g.siteEdge k Q i j
  change (∑ i, R i) + (∑ i, ∑ j, E i j) / 2 = _
  rw [← Equiv.sum_comp (siteEquiv J) R,
    ← Equiv.sum_comp (siteEquiv J) (fun i => ∑ j, E i j)]
  simp_rw [← Equiv.sum_comp (siteEquiv J) (fun j => E _ j)]
  simp only [R, E, Q, Capacity.Data.siteEdge, numberedTuple, Function.comp_apply,
    Equiv.symm_apply_apply, hR, hK]
  exact ordered_score μ U P Y₀ X Y M positive hQ

/-- For projections, the score that counts only the upper triangle is the same score. -/
theorem data_site_score (μ : ℝ) (U P Y₀ : g.SiteMatrix k)
    (X Y M : J → g.SiteMatrix k) (positive : J → Bool)
    (hR : ∀ s, g.siteBlock k (g.lift k g.R) (siteEquiv J s) (siteEquiv J s) =
      field U M positive s)
    (hK : ∀ s t, g.siteBlock k (g.lift k g.K) (siteEquiv J s) (siteEquiv J t) =
      coupling μ M positive s t)
    (hskew : g.Kᵀ = -g.K)
    (hzero : ∀ (i : Fin (2 * (Fintype.card J + 1))) (x y : Fin g.m),
      g.K (finProdFinEquiv (i,x)) (finProdFinEquiv (i,y)) = 0)
    (hQ : ∀ s, (siteTuple P Y₀ X Y s)ᵀ = siteTuple P Y₀ X Y s) :
    g.siteScore k (numberedTuple J P Y₀ X Y) =
      Ties.sigma μ U P Y₀ X Y M positive := by
  rw [← g.orderedSiteScore_eq_siteScore k hskew hzero (numberedTuple J P Y₀ X Y)
    (fun i => hQ ((siteEquiv J).symm i))]
  exact data_ordered_score g k μ U P Y₀ X Y M positive hR hK hQ

omit [DecidableEq J] in
/-- The assembled exact tuple has half the total trace. -/
theorem assembled_exact_trace (P : g.SiteMatrix k) :
    (g.siteAssemble k (numberedTuple J P (1 - P) (fun _ => P) (fun _ => 1 - P))).trace =
      ((2 * (Fintype.card J + 1) * g.m : ℕ) : ℝ) * k / 2 := by
  rw [g.trace_siteAssemble, numbered_exact_trace, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, ← Nat.mul_assoc, Nat.cast_mul]

section Rational

variable {m : ℕ}

/-- Rational coefficient lift to the product of the within-site and time coordinates. -/
def replicate (m k : ℕ) :
    Matrix (Fin m) (Fin m) ℚ →+* Matrix (Fin m × Fin k) (Fin m × Fin k) ℝ :=
  let tensor : Matrix (Fin m) (Fin m) ℝ →+* Matrix (Fin m × Fin k) (Fin m × Fin k) ℝ :=
    { toFun := fun A => A ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℝ)
      map_one' := one_kronecker_one
      map_zero' := zero_kronecker _
      map_add' := fun A B => add_kronecker A B _
      map_mul' := fun A B => by
        simpa only [one_mul] using mul_kronecker_mul A B
          (1 : Matrix (Fin k) (Fin k) ℝ) (1 : Matrix (Fin k) (Fin k) ℝ) }
  tensor.comp ((Rat.castHom ℝ).mapMatrix)

@[simp] theorem repeat_apply (k : ℕ) (A : Matrix (Fin m) (Fin m) ℚ) (x y : Fin m × Fin k) :
    replicate m k A x y = if x.2 = y.2 then (A x.1 y.1 : ℝ) else 0 := by
  change (A x.1 y.1 : ℝ) * (1 : Matrix (Fin k) (Fin k) ℝ) x.2 y.2 = _
  rw [Matrix.one_apply]
  split <;> simp

@[simp] theorem repeat_transpose (k : ℕ) (A : Matrix (Fin m) (Fin m) ℚ) :
    replicate m k Aᵀ = (replicate m k A)ᵀ := by
  ext x y
  simp [eq_comm]

@[simp] theorem repeat_smul (k : ℕ) (r : ℚ) (A : Matrix (Fin m) (Fin m) ℚ) :
    replicate m k (r • A) = (r : ℝ) • replicate m k A := by
  ext x y
  by_cases h : x.2 = y.2 <;> simp [h, smul_eq_mul]

open scoped Matrix.Norms.L2Operator in
/-- Tensoring with the time identity preserves any upper bound on the operator norm. -/
theorem replicate_norm_le (k : ℕ) (A : Matrix (Fin m) (Fin m) ℚ) :
    ‖replicate m k A‖ ≤ ‖(Rat.castHom ℝ).mapMatrix A‖ := by
  let B := (Rat.castHom ℝ).mapMatrix A
  let slice (v : EuclideanSpace ℝ (Fin m × Fin k)) (t : Fin k) : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 fun i => v (i,t)
  have hnorm (v : EuclideanSpace ℝ (Fin m × Fin k)) :
      ‖v‖ ^ 2 = ∑ t, ‖slice v t‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [EuclideanSpace.real_norm_sq_eq, slice]
  rw [l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B)
  intro v
  change ‖(replicate m k A).toEuclideanLin v‖ ≤ ‖B‖ * ‖v‖
  have hslice (t : Fin k) :
      slice ((replicate m k A).toEuclideanLin v) t = B.toEuclideanLin (slice v t) := by
    ext i
    change (∑ j, replicate m k A (i,t) j * v j) = ∑ j, (A i j : ℝ) * v (j,t)
    rw [Fintype.sum_prod_type]
    simp [ite_mul]
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
    mul_pow, hnorm, hnorm v, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t _
  rw [hslice, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (B.l2_opNorm_mulVec (slice v t)) 2

omit [DecidableEq J] in
theorem repeat_field (k : ℕ) (U : Matrix (Fin m) (Fin m) ℚ)
    (M : J → Matrix (Fin m) (Fin m) ℚ) (positive : J → Bool) (s : Site J) :
    replicate m k (field U M positive s) =
      field (replicate m k U) (fun j => replicate m k (M j)) positive s := by
  obtain ⟨i,b⟩ := s
  cases i <;> cases b <;>
    simp only [field, map_add, map_zero, map_sum, map_mul, repeat_transpose, repeat_smul]
  · congr 1
    exact Finset.sum_congr rfl fun j _ => by cases positive j <;> simp
  all_goals split <;> simp

omit [Fintype J] in
theorem repeat_forward (k : ℕ) (μ : ℚ) (M : J → Matrix (Fin m) (Fin m) ℚ)
    (positive : J → Bool) (s t : Site J) :
    replicate m k (forward μ M positive s t) =
      forward (μ : ℝ) (fun j => replicate m k (M j)) positive s t := by
  obtain ⟨i,a⟩ := s
  obtain ⟨j,b⟩ := t
  cases i <;> cases a <;> cases j <;> cases b <;>
    simp only [forward, repeat_smul, map_one, map_zero, Rat.cast_neg]
  all_goals split <;> simp

omit [Fintype J] in
theorem repeat_coupling (k : ℕ) (μ : ℚ) (M : J → Matrix (Fin m) (Fin m) ℚ)
    (positive : J → Bool) (s t : Site J) :
    replicate m k (coupling μ M positive s t) =
      coupling (μ : ℝ) (fun j => replicate m k (M j)) positive s t := by
  simp only [coupling, map_sub, repeat_transpose, repeat_forward]

/-- Diagonal data extracted from the field matrix at each numbered site. -/
def rationalFields (U : Matrix (Fin m) (Fin m) ℚ) (M : J → Matrix (Fin m) (Fin m) ℚ)
    (positive : J → Bool) : Capacity.EncodeBlocks.Fields (2 * (Fintype.card J + 1)) m :=
  fun i x => field U M positive ((siteEquiv J).symm i) x x

/-- Above the diagonal, the coefficient is the directed coupling. -/
def rationalCouplings (μ : ℚ) (M : J → Matrix (Fin m) (Fin m) ℚ)
    (positive : J → Bool) : Capacity.EncodeBlocks.Couplings (2 * (Fintype.card J + 1)) m :=
  fun i j => forward μ M positive ((siteEquiv J).symm i) ((siteEquiv J).symm j)

/-- The explicitly generated rational data with (2(|J|+1)) sites. -/
abbrev rationalData (hm : 0 < m) (μ b₀ : ℚ) (U : Matrix (Fin m) (Fin m) ℚ)
    (M : J → Matrix (Fin m) (Fin m) ℚ) (positive : J → Bool) :
    Capacity.Data (2 * (Fintype.card J + 1)) :=
  Capacity.EncodeBlocks.data hm (rationalCouplings μ M positive) (rationalFields U M positive) b₀

theorem rationalData_K (hm : 0 < m) (k : ℕ) (μ b₀ : ℚ)
    (U : Matrix (Fin m) (Fin m) ℚ) (M : J → Matrix (Fin m) (Fin m) ℚ)
    (positive : J → Bool) (s t : Site J) :
    let d := rationalData hm μ b₀ U M positive
    d.siteBlock k (d.lift k d.K) (siteEquiv J s) (siteEquiv J t) =
      coupling (μ : ℝ) (fun j => replicate m k (M j)) positive s t := by
  dsimp only
  rw [← repeat_coupling]
  let d := rationalData hm μ b₀ U M positive
  have upper (u v : Site J) (h : siteEquiv J u < siteEquiv J v) :
      d.siteBlock k (d.lift k d.K) (siteEquiv J u) (siteEquiv J v) =
        replicate m k (coupling μ M positive u v) := by
    rw [coupling, forward_zero_of_ge μ M positive v u h.le, transpose_zero, sub_zero]
    ext x y
    rw [Capacity.EncodeBlocks.siteBlock_K_upper hm _ _ b₀ k h, repeat_apply]
    simp only [rationalCouplings, Equiv.symm_apply_apply]
  rcases lt_trichotomy (siteEquiv J s) (siteEquiv J t) with h | h | h
  · exact upper s t h
  · have he := (siteEquiv J).injective h
    subst t
    rw [coupling_self, map_zero]
    ext x y
    simp [Capacity.Data.siteBlock_lift]
  · rw [Capacity.Data.siteBlock_lift_skew d k (Capacity.EncodeBlocks.skew hm _ _ b₀)
      (siteEquiv J t) (siteEquiv J s), upper t s h, coupling_swap μ M positive t s,
      map_neg, repeat_transpose]

theorem rationalData_R (hm : 0 < m) (k : ℕ) (μ b₀ : ℚ)
    (U : Matrix (Fin m) (Fin m) ℚ) (M : J → Matrix (Fin m) (Fin m) ℚ)
    (positive : J → Bool)
    (hdiag : ∀ (s : Site J) (x y : Fin m), x ≠ y → field U M positive s x y = 0)
    (s : Site J) :
    let d := rationalData hm μ b₀ U M positive
    d.siteBlock k (d.lift k d.R) (siteEquiv J s) (siteEquiv J s) =
      field (replicate m k U) (fun j => replicate m k (M j)) positive s := by
  dsimp only
  rw [← repeat_field, Capacity.EncodeBlocks.siteBlock_R_diag hm _ _ b₀ k (siteEquiv J s)]
  ext x y
  rw [repeat_apply, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst y
    simp [rationalFields]
  · by_cases ht : x.2 = y.2
    · have hxy' : x.1 ≠ y.1 := fun h => hxy (Prod.ext h ht)
      simp [hxy, ht, hdiag s _ _ hxy']
    · simp [hxy, ht]

set_option maxHeartbeats 800000 in
/-- The rational coefficients attain exactly the real site score at every repetition. -/
theorem rational_site_score (hm : 0 < m) (k : ℕ) (μ b₀ : ℚ)
    (U : Matrix (Fin m) (Fin m) ℚ) (M : J → Matrix (Fin m) (Fin m) ℚ)
    (positive : J → Bool)
    (hdiag : ∀ (s : Site J) (x y : Fin m), x ≠ y → field U M positive s x y = 0)
    (P Y₀ : Matrix (Fin m × Fin k) (Fin m × Fin k) ℝ)
    (X Y : J → Matrix (Fin m × Fin k) (Fin m × Fin k) ℝ)
    (hQ : ∀ s, (siteTuple P Y₀ X Y s)ᵀ = siteTuple P Y₀ X Y s) :
    (rationalData hm μ b₀ U M positive).siteScore k (numberedTuple J P Y₀ X Y) =
      Ties.sigma (μ : ℝ) (replicate m k U) P Y₀ X Y (fun j => replicate m k (M j)) positive := by
  exact data_site_score (rationalData hm μ b₀ U M positive) k (μ : ℝ) (replicate m k U)
    P Y₀ X Y (fun j => replicate m k (M j)) positive
    (rationalData_R hm k μ b₀ U M positive hdiag)
    (rationalData_K hm k μ b₀ U M positive)
    (Capacity.EncodeBlocks.skew hm _ _ b₀)
    (Capacity.EncodeBlocks.zero_site hm _ _ b₀) hQ

omit [DecidableEq J] in
/-- Diagonal Gram matrices ensure that all site field corrections are diagonal. -/
theorem field_offdiag (U : Matrix (Fin m) (Fin m) ℚ) (M : J → Matrix (Fin m) (Fin m) ℚ)
    (positive : J → Bool)
    (hU : ∀ x y, x ≠ y → U x y = 0)
    (hleft : ∀ j x y, x ≠ y → (M j * (M j)ᵀ) x y = 0)
    (hright : ∀ j x y, x ≠ y → ((M j)ᵀ * M j) x y = 0)
    (s : Site J) (x y : Fin m) (hxy : x ≠ y) : field U M positive s x y = 0 := by
  obtain ⟨i,b⟩ := s
  cases i <;> cases b <;>
    simp [field, Matrix.sum_apply, hU x y hxy]
  · exact Finset.sum_eq_zero fun j _ => by cases positive j <;> simp [hleft j x y hxy]
  all_goals split <;> simp [hright _ x y hxy]

omit [Fintype J] in
private theorem forward_cases (μ : ℚ) (M : J → Matrix (Fin m) (Fin m) ℚ)
    (positive : J → Bool) (s t : Site J) :
    forward μ M positive s t = 0 ∨ forward μ M positive s t = (-μ) • 1 ∨
      ∃ j, forward μ M positive s t = -M j := by
  obtain ⟨i,a⟩ := s
  obtain ⟨j,b⟩ := t
  cases i <;> cases a <;> cases j <;> cases b <;> simp only [forward, true_or, or_true]
  all_goals split <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
    exact Or.inr (Or.inr ⟨_, rfl⟩)

theorem rational_coupling_nonpos (μ : ℚ) (M : J → Matrix (Fin m) (Fin m) ℚ)
    (positive : J → Bool) (hμ : 0 ≤ μ) (hM : ∀ j x y, 0 ≤ M j x y)
    (i j : Fin (2 * (Fintype.card J + 1))) (x y : Fin m) :
    rationalCouplings μ M positive i j x y ≤ 0 := by
  unfold rationalCouplings
  rcases forward_cases μ M positive ((siteEquiv J).symm i) ((siteEquiv J).symm j)
    with h | h | ⟨s,h⟩
  · rw [h]; simp
  · rw [h, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    split <;> simp [hμ]
  · rw [h, Matrix.neg_apply]
    exact neg_nonpos.mpr (hM s x y)

omit [Fintype J] in
private theorem partial_scaled_identity (μ : ℚ) :
    Capacity.EncodeBlocks.PartialPermutation ((-μ) • (1 : Matrix (Fin m) (Fin m) ℚ)) := by
  have eq_of_ne_zero (x y : Fin m) :
      ((-μ) • (1 : Matrix (Fin m) (Fin m) ℚ)) x y ≠ 0 → x = y := by
    intro h
    by_contra hn
    simp [hn] at h
  exact ⟨fun x y z hy hz => (eq_of_ne_zero x y hy).symm.trans (eq_of_ne_zero x z hz),
    fun x y z hy hz => (eq_of_ne_zero y x hy).trans (eq_of_ne_zero z x hz).symm⟩

theorem rational_coupling_partial (μ : ℚ) (M : J → Matrix (Fin m) (Fin m) ℚ)
    (positive : J → Bool) (hM : ∀ j, Capacity.EncodeBlocks.PartialPermutation (M j))
    (i j : Fin (2 * (Fintype.card J + 1))) :
    Capacity.EncodeBlocks.PartialPermutation (rationalCouplings μ M positive i j) := by
  unfold rationalCouplings
  rcases forward_cases μ M positive ((siteEquiv J).symm i) ((siteEquiv J).symm j)
    with h | h | ⟨s,h⟩
  · rw [h]
    simpa using partial_scaled_identity (m := m) 0
  · rw [h]
    exact partial_scaled_identity μ
  · rw [h]
    simpa only [Capacity.EncodeBlocks.PartialPermutation, Matrix.neg_apply, neg_ne_zero] using hM s

/-- An upper coupling entry is zero, a tie weight, or the negative of a supplied entry. -/
theorem rational_coupling_entry (μ : ℚ) (M : J → Matrix (Fin m) (Fin m) ℚ)
    (positive : J → Bool) (values : Finset ℚ)
    (h₀ : 0 ∈ values) (hμ : -μ ∈ values) (hM : ∀ j x y, -(M j x y) ∈ values)
    (i j : Fin (2 * (Fintype.card J + 1))) (x y : Fin m) :
    rationalCouplings μ M positive i j x y ∈ values := by
  unfold rationalCouplings
  rcases forward_cases μ M positive ((siteEquiv J).symm i) ((siteEquiv J).symm j)
    with h | h | ⟨s,h⟩
  · simpa only [h, Matrix.zero_apply] using h₀
  · rw [h, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    split <;> simp [h₀, hμ]
  · simpa only [h, Matrix.neg_apply] using hM s x y

omit [DecidableEq J] in
/-- Partial-permutation couplings have diagonal Gram matrices on both sides. -/
theorem field_offdiag_of_partial (U : Matrix (Fin m) (Fin m) ℚ)
    (M : J → Matrix (Fin m) (Fin m) ℚ) (positive : J → Bool)
    (hU : ∀ x y, x ≠ y → U x y = 0)
    (hM : ∀ j, Capacity.EncodeBlocks.PartialPermutation (M j))
    (s : Site J) (x y : Fin m) (hxy : x ≠ y) : field U M positive s x y = 0 := by
  apply field_offdiag U M positive hU _ _ s x y hxy
  · intro j p q hpq
    simp only [Matrix.mul_apply, transpose_apply]
    apply Finset.sum_eq_zero
    intro r _
    by_cases h : M j p r = 0
    · simp [h]
    · have h' : M j q r = 0 := by
        by_contra hn
        exact hpq ((hM j).2 r p q h hn)
      simp [h']
  · intro j p q hpq
    simp only [Matrix.mul_apply, transpose_apply]
    apply Finset.sum_eq_zero
    intro r _
    by_cases h : M j r p = 0
    · simp [h]
    · have h' : M j r q = 0 := by
        by_contra hn
        exact hpq ((hM j).1 r p q h hn)
      simp [h']

/-- The rational baseline specified by the copy-and-complement construction. -/
def rationalBaseline (J : Type*) [Fintype J] (a μ : ℚ) : ℚ :=
  (2 * (Fintype.card J : ℚ) + 1) * μ ^ 2 - a

omit [DecidableEq J] in
theorem cast_baseline (a μ : ℚ) :
    (rationalBaseline J a μ : ℝ) = Ties.baseline J (a : ℝ) (μ : ℝ) := by
  simp [rationalBaseline, Ties.baseline]

open scoped Matrix.Norms.L2Operator in
set_option maxHeartbeats 1500000 in
/-- Reduce the signed single-projection objective to the assembled projection game. -/
theorem rational_game (hm : 0 < m) (a μ γ : ℚ) (B : ℝ)
    (U : Matrix (Fin m) (Fin m) ℚ) (M : J → Matrix (Fin m) (Fin m) ℚ)
    (positive : J → Bool) (c : Nat.Partrec.Code)
    (hdiag : ∀ (s : Site J) (x y : Fin m), x ≠ y → field U M positive s x y = 0)
    (hμ : 0 < μ)
    (hB : ∀ k, 0 < k → ∀ j, ‖replicate m k (M j)‖ ≤ B)
    (hgap : 3 * (Fintype.card J : ℝ) ^ 2 * B ^ 4 / (μ : ℝ) ^ 2 ≤ (γ : ℝ) / 2)
    (yes : (c.eval 0).Dom → ∃ k : ℕ, 0 < k ∧
      ∃ P : Matrix (Fin m × Fin k) (Fin m × Fin k) ℝ, IsProjection P ∧
        Ties.objective (a : ℝ) (replicate m k U) P (fun j => replicate m k (M j)) positive = 0)
    (no : ¬ (c.eval 0).Dom → ∀ k : ℕ, 0 < k →
      ∀ P : Matrix (Fin m × Fin k) (Fin m × Fin k) ℝ, IsProjection P →
        Ties.objective (a : ℝ) (replicate m k U) P (fun j => replicate m k (M j)) positive ≤ -(γ : ℝ)) :
    (rationalData hm μ (rationalBaseline J a μ) U M positive).Game c (γ / 2) := by
  let b₀ := rationalBaseline J a μ
  let d := rationalData hm μ b₀ U M positive
  have symmetry (k : ℕ) (P Y₀ : d.SiteMatrix k) (X Y : J → d.SiteMatrix k)
      (hQ : ∀ i, IsProjection (numberedTuple J P Y₀ X Y i)) :
      ∀ s, (siteTuple P Y₀ X Y s)ᵀ = siteTuple P Y₀ X Y s := by
    intro s
    simpa only [numberedTuple, Function.comp_apply, Equiv.symm_apply_apply] using
      (hQ (siteEquiv J s)).1
  apply d.game_of_siteScore (Capacity.EncodeBlocks.data_A hm _ _ b₀)
    (Capacity.EncodeBlocks.skew hm _ _ b₀) (Capacity.EncodeBlocks.zero_site hm _ _ b₀)
  · intro hc
    obtain ⟨k, hk, P, hP, hJ⟩ := yes hc
    let _ : Nonempty (Fin m × Fin k) := ⟨(⟨0, hm⟩, ⟨0, hk⟩)⟩
    have hC := complement_projection P hP
    have hQ := numbered_tuple_projection P (1 - P) (fun _ : J => P) (fun _ => 1 - P)
      hP hC (fun _ => hP) (fun _ => hC)
    refine ⟨k, hk, _, hQ, ?_, ?_⟩
    · rw [numbered_exact_trace, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        ← Nat.mul_assoc, Nat.cast_mul]
    change (b₀ : ℝ) ≤ d.siteScore k (numberedTuple J P (1 - P) (fun _ => P) (fun _ => 1 - P))
    rw [rational_site_score hm k μ b₀ U M positive hdiag _ _ _ _ (symmetry k _ _ _ _ hQ),
      Ties.sigma_exact _ (a : ℝ) _ _ _ _ hP, hJ, add_zero, cast_baseline]
  · intro hc k hk Q hQ
    let _ : Nonempty (Fin m × Fin k) := ⟨(⟨0, hm⟩, ⟨0, hk⟩)⟩
    obtain ⟨⟨P,Y₀,X,Y⟩, rfl⟩ := numbered_tuple_surjective (J := J) Q
    have hproj (s : Site J) : IsProjection (siteTuple P Y₀ X Y s) := by
      simpa only [numberedTuple, Function.comp_apply, Equiv.symm_apply_apply] using
        hQ (siteEquiv J s)
    have hP : IsProjection P := hproj (none, false)
    have hY₀ : IsProjection Y₀ := hproj (none, true)
    have hX (j : J) : IsProjection (X j) := hproj (some j, false)
    have hY (j : J) : IsProjection (Y j) := hproj (some j, true)
    change d.siteScore k (numberedTuple J P Y₀ X Y) ≤ (b₀ : ℝ) - ((γ / 2 : ℚ) : ℝ)
    rw [rational_site_score hm k μ b₀ U M positive hdiag P Y₀ X Y
      (fun s => (hproj s).1), cast_baseline, Rat.cast_div, Rat.cast_ofNat]
    exact Ties.sigma_gap (μ : ℝ) (a : ℝ) B (γ : ℝ) (replicate m k U) P Y₀ X Y
      (fun j => replicate m k (M j)) positive (by exact_mod_cast hμ) hP hY₀
      hX hY (hB k hk) (no hc k hk P hP) hgap

end Rational

end
end Capacity.EncodeSites
