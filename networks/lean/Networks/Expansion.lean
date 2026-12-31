import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Capacity.Edges
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Replace a core vertex by one copy per designated clique incidence.
Each old edge joins all copies of its endpoints. Extra readout vertices
are kept once. The pressure bound uses the copy of largest rank in each
fibre. No agreement between copies is assumed.

An assignment takes values in a type A. The intended A is the type of
orthogonal projections in one finite dimension, the rank is normalized
trace and the overlap of P and Q is the normalized trace of P Q.
-/

noncomputable section

namespace Networks.Expansion

variable {I C W A : Type}

/-- The two endpoints are ordered to match a directed interference link. -/
abbrev Edge (V : Type) := V × V

/-- An edge in the expanded graph projects to an old edge. -/
def edges [Fintype C] [Fintype W] (p : C → I) (E : Finset (Edge (I ⊕ W))) :
    Finset (Edge (C ⊕ W)) := by
  classical
  exact Finset.univ.filter fun e => Prod.map (Sum.map p id) (Sum.map p id) e ∈ E

@[simp] theorem mem_edges [Fintype C] [Fintype W]
    {p : C → I} {E : Finset (Edge (I ⊕ W))} {e : Edge (C ⊕ W)} :
    e ∈ edges p E ↔ Prod.map (Sum.map p id) (Sum.map p id) e ∈ E := by
  classical
  simp [edges]

theorem loopless [Fintype C] [Fintype W] (p : C → I) {E : Finset (Edge (I ⊕ W))}
    (h : ∀ i, (i,i) ∉ E) (i : C ⊕ W) : (i,i) ∉ edges p E :=
  fun hi => h (Sum.map p id i) (mem_edges.mp hi)

/-- A finite nonempty fibre contains a copy of maximal rank. -/
theorem representatives [Fintype C] {p : C → I} (hp : Function.Surjective p) (r : C → ℝ) :
    ∃ s : I → C, Function.RightInverse s p ∧ ∀ c, r c ≤ r (s (p c)) := by
  classical
  have h (i : I) : ∃ c, p c = i ∧ ∀ d, p d = i → r d ≤ r c := by
    obtain ⟨b, hb⟩ := hp i
    let fibre := Finset.univ.filter fun c => p c = i
    obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image fibre r
      ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩
    exact ⟨c, (Finset.mem_filter.mp hc).2, fun d hd =>
      hmax d (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩)⟩
  choose s hs hmax using h
  exact ⟨s, hs, fun c => hmax (p c) c rfl⟩

/-- Sum of the ranks at the core copies. -/
def coreRank [Fintype C] (rank : A → ℝ) (X : C ⊕ W → A) : ℝ :=
  ∑ c, rank (X (.inl c))

/-- The extra vertices have a common reward per unit rank. -/
def readout [Fintype W] (rank : A → ℝ) (X : I ⊕ W → A) : ℝ :=
  ∑ w, rank (X (.inr w))

/-- Edge overlap with one summand per physical edge. -/
def loss {V : Type} (E : Finset (Edge V)) (overlap : A → A → ℝ) (X : V → A) : ℝ :=
  ∑ e ∈ E, overlap (X e.1) (X e.2)

/-- The old core rank is counted once for each clique containing a vertex.
For m cliques the coefficient of an edge is one plus twice the number
of those cliques containing the edge. -/
def defect [Fintype C] (p : C → I) (E : Finset (Edge (I ⊕ W)))
    (coef : Edge (I ⊕ W) → ℝ) (m : ℝ) (rank : A → ℝ)
    (overlap : A → A → ℝ) (Y : I ⊕ W → A) : ℝ :=
  m - (∑ c, rank (Y (.inl (p c)))) +
    ∑ e ∈ E, coef e * overlap (Y e.1) (Y e.2)

private theorem edge_sum_le [Fintype C] [Fintype W] {p : C → I} {s : I → C}
    (hs : Function.RightInverse s p) (E : Finset (Edge (I ⊕ W)))
    (f : Edge (C ⊕ W) → ℝ) (hf : ∀ e, 0 ≤ f e) :
    ∑ e ∈ E, f (Prod.map (Sum.map s id) (Sum.map s id) e) ≤
      ∑ e ∈ edges p E, f e := by
  classical
  let lift := Prod.map (Sum.map s (id : W → W)) (Sum.map s (id : W → W))
  have hleft : Function.LeftInverse (Prod.map (Sum.map p id) (Sum.map p id)) lift := by
    have h (v : I ⊕ W) : Sum.map p id (Sum.map s id v) = v := by
      cases v with
      | inl i => exact congrArg Sum.inl (hs i)
      | inr _ => rfl
    intro e
    exact Prod.ext (h e.1) (h e.2)
  have hsub : E.image lift ⊆ edges p E := by
    intro e he
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
    exact mem_edges.mpr ((hleft d).symm ▸ hd)
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := f) hsub
    (fun e _ _ => hf e)
  rw [Finset.sum_image hleft.injective.injOn] at hsum
  exact hsum

/-- The old defect on maximum-rank representatives is bounded by the
expanded rank deficit plus B times the physical overlap. -/
theorem max_representative [Fintype C] [Fintype W]
    {p : C → I} (hp : Function.Surjective p) (E : Finset (Edge (I ⊕ W)))
    (coef : Edge (I ⊕ W) → ℝ) {B : ℝ} (hB : 0 ≤ B) (hc : ∀ e ∈ E, coef e ≤ B)
    (m : ℝ) (rank : A → ℝ) (overlap : A → A → ℝ) (ho : ∀ a b, 0 ≤ overlap a b)
    (X : C ⊕ W → A) :
    ∃ Y : I ⊕ W → A, (∀ w, Y (.inr w) = X (.inr w)) ∧
      defect p E coef m rank overlap Y ≤
        m - coreRank rank X + B * loss (edges p E) overlap X := by
  obtain ⟨s, hs, hmax⟩ := representatives hp fun c => rank (X (.inl c))
  let Y := X ∘ Sum.map s (id : W → W)
  refine ⟨Y, fun _ => rfl, add_le_add (sub_le_sub_left (Finset.sum_le_sum
    (fun c _ => hmax c)) _) ?_⟩
  calc
    _ ≤ ∑ e ∈ E, B * overlap (Y e.1) (Y e.2) :=
      Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_right (hc e he) (ho _ _)
    _ = B * loss E overlap Y := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (edge_sum_le hs E
      (fun e => overlap (X e.1) (X e.2)) (fun _ => ho _ _)) hB

/-- Comparison on the original graph, uniform over the allowed assignments.
The two bounds refer to the same defect, with no additive tolerance. -/
def ReadoutBound [Fintype C] [Fintype W] (p : C → I)
    (E : Finset (Edge (I ⊕ W))) (coef : Edge (I ⊕ W) → ℝ)
    (m : ℝ) (rank : A → ℝ) (overlap : A → A → ℝ) (u K : ℝ) : Prop :=
  ∀ Y : I ⊕ W → A, 0 ≤ defect p E coef m rank overlap Y ∧
    readout rank Y ≤ u + K * defect p E coef m rank overlap Y

/-- Absorb the defect at the core slope η and the overlaps at price κ.
The remaining two terms quantify the slack in both absorptions. -/
theorem pressure_slack {D F R H m u B K η σ κ : ℝ}
    (hD : D ≤ m - R + B * F) (hH : H ≤ u + K * D)
    (hη : 0 ≤ η) (hσ : 0 ≤ σ) :
    η * (R - m) + σ * (H - u) - κ * F ≤
      (K * σ - η) * D + (B * η - κ) * F := by
  linarith only [mul_le_mul_of_nonneg_left hD hη, mul_le_mul_of_nonneg_left hH hσ]

/-- Lift the uniform readout comparison to a pressure estimate for every
assignment on the new graph, including unequal ranks at copies of one vertex. -/
theorem ReadoutBound.pressure [Fintype C] [Fintype W]
    {p : C → I} {E : Finset (Edge (I ⊕ W))} {coef : Edge (I ⊕ W) → ℝ}
    {m : ℝ} {rank : A → ℝ} {overlap : A → A → ℝ} {u K : ℝ}
    (h : ReadoutBound p E coef m rank overlap u K)
    (hp : Function.Surjective p) (ho : ∀ a b, 0 ≤ overlap a b)
    {B : ℝ} (hB : 0 ≤ B) (hc : ∀ e ∈ E, coef e ≤ B)
    {η σ κ : ℝ} (hη : 0 ≤ η) (hσ : 0 ≤ σ) (hpay : K * σ ≤ η) (hprice : B * η ≤ κ)
    (X : C ⊕ W → A) :
    η * (coreRank rank X - m) + σ * (readout rank X - u) -
      κ * loss (edges p E) overlap X ≤ 0 := by
  obtain ⟨Y, hY, hd⟩ := max_representative hp E coef hB hc m rank overlap ho X
  obtain ⟨h0, hu⟩ := h Y
  have he : readout rank Y = readout rank X := by simp only [readout, hY]
  rw [he] at hu
  have hF : 0 ≤ loss (edges p E) overlap X := Finset.sum_nonneg fun _ _ => ho _ _
  exact (pressure_slack (κ := κ) hd hu hη hσ).trans
    (add_nonpos (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hpay) h0)
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hprice) hF))

/-- Lower witnesses lift by duplicating each core projection and leaving all
readouts unchanged. All lifted edge products still vanish. -/
theorem lift_exact [Fintype C] [Fintype W] (p : C → I)
    (E : Finset (Edge (I ⊕ W))) (rank : A → ℝ) (overlap : A → A → ℝ)
    (Y : I ⊕ W → A) {ρ : ℝ} (hr : ∀ i, rank (Y (.inl i)) = ρ)
    (hz : ∀ e ∈ E, overlap (Y e.1) (Y e.2) = 0) :
    ∃ X : C ⊕ W → A, (∀ c, rank (X (.inl c)) = ρ) ∧ (∀ w, X (.inr w) = Y (.inr w)) ∧
      (∀ e ∈ edges p E, overlap (X e.1) (X e.2) = 0) ∧
      coreRank rank X = (Fintype.card C : ℝ) * ρ ∧
      readout rank X = readout rank Y ∧ loss (edges p E) overlap X = 0 := by
  let X := Y ∘ Sum.map p (id : W → W)
  have he : ∀ e ∈ edges p E, overlap (X e.1) (X e.2) = 0 := fun _ h =>
    hz _ (mem_edges.mp h)
  refine ⟨X, fun c => hr (p c), fun _ => rfl, he, ?_, rfl, Finset.sum_eq_zero he⟩
  simp [coreRank, X, hr]

variable {J T V : Type}

/-- The clique incidence of an edge is counted with its orientation in E. -/
def coefficient [Fintype J] (Q : J → Finset (Edge V)) (e : Edge V) : ℝ := by
  classical
  exact 1 + 2 * ((Finset.univ.filter fun j => e ∈ Q j).card : ℝ)

theorem coefficient_le [Fintype J] (Q : J → Finset (Edge V)) (e : Edge V) :
    coefficient Q e ≤ 1 + 2 * (Fintype.card J : ℝ) := by
  classical
  unfold coefficient
  have hc : ((Finset.univ.filter fun j => e ∈ Q j).card : ℝ) ≤
      (Fintype.card J : ℝ) := Nat.cast_le.mpr (Finset.card_le_univ _)
  exact add_le_add_right (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 2)) _

theorem weighted_loss [Fintype J] (E : Finset (Edge V)) (Q : J → Finset (Edge V))
    (hQ : ∀ j, Q j ⊆ E) (overlap : A → A → ℝ) (Y : V → A) :
    (∑ e ∈ E, coefficient Q e * overlap (Y e.1) (Y e.2)) =
      loss E overlap Y + ∑ j, 2 * loss (Q j) overlap Y := by
  classical
  let f : Edge V → ℝ := fun e => overlap (Y e.1) (Y e.2)
  have h (e : Edge V) :
      coefficient Q e * f e = f e + ∑ j, if e ∈ Q j then 2 * f e else 0 := by
    unfold coefficient
    rw [← Finset.sum_boole, add_mul, one_mul, Finset.mul_sum, Finset.sum_mul]
    simp
  change (∑ e ∈ E, coefficient Q e * f e) = (∑ e ∈ E, f e) + ∑ j, 2 * ∑ e ∈ Q j, f e
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_comm (s := E) (t := Finset.univ)]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : E.filter (fun e => e ∈ Q j) = Q j := by
    ext e
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun h => hQ j h
  rw [← Finset.sum_filter, he, Finset.mul_sum]

/-- Expanding each clique's squared partition error gives one constant,
minus the sum of its ranks, plus twice its edge overlaps. -/
theorem defect_eq [Fintype J] [Fintype T]
    (p : J × T → I) (E : Finset (Edge (I ⊕ W))) (Q : J → Finset (Edge (I ⊕ W)))
    (hQ : ∀ j, Q j ⊆ E) (rank : A → ℝ) (overlap : A → A → ℝ) (Y : I ⊕ W → A) :
    defect p E (coefficient Q) (Fintype.card J) rank overlap Y =
      (∑ j, (1 - (∑ t, rank (Y (.inl (p (j,t))))) + 2 * loss (Q j) overlap Y)) +
      loss E overlap Y := by
  unfold defect
  rw [weighted_loss E Q hQ, Fintype.sum_prod_type, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  ring

/-- One oriented edge for each distinct pair of positions in a clique. -/
def clique [Fintype T] [LinearOrder T] (f : T → V) : Finset (Edge V) := by
  classical
  exact (Finset.univ.filter fun e : T × T => e.1 < e.2).image (Prod.map f f)

private theorem loss_clique [Fintype T] [LinearOrder T] {f : T → V}
    (hf : Function.Injective f) (overlap : A → A → ℝ) (Y : V → A) :
    loss (clique f) overlap Y =
      ∑ e : T × T, if e.1 < e.2 then overlap (Y (f e.1)) (Y (f e.2)) else 0 := by
  classical
  have hi : Function.Injective (Prod.map f f) := by
    intro a b h
    exact Prod.ext (hf (congrArg Prod.fst h)) (hf (congrArg Prod.snd h))
  unfold loss clique
  rw [Finset.sum_image hi.injOn, Finset.sum_filter]
  rfl

/-- Separate the diagonal of a symmetric array and count the strict upper
triangle twice. This is the ordered-pair step of Capacity.LossExpansion. -/
private theorem triangle [Fintype T] [LinearOrder T]
    (f : T → T → ℝ) (hf : ∀ a b, f a b = f b a) :
    (∑ a, ∑ b, f a b) = (∑ a, f a a) +
      2 * ∑ e : T × T, if e.1 < e.2 then f e.1 e.2 else 0 := by
  have hswap : (∑ e : T × T, if e.2 < e.1 then f e.1 e.2 else 0) =
      ∑ e : T × T, if e.1 < e.2 then f e.1 e.2 else 0 := by
    rw [← Equiv.sum_comp (Equiv.prodComm T T)
      (fun e => if e.1 < e.2 then f e.1 e.2 else 0)]
    apply Finset.sum_congr rfl
    intro e _
    change (if e.2 < e.1 then f e.1 e.2 else 0) = (if e.2 < e.1 then f e.2 e.1 else 0)
    rw [hf]
  have hdiag : (∑ e : T × T, if e.1 = e.2 then f e.1 e.2 else 0) = ∑ a, f a a := by
    simp only [Fintype.sum_prod_type, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [two_mul, ← hdiag, ← Fintype.sum_prod_type (fun e : T × T => f e.1 e.2)]
  conv_rhs => rhs; lhs; rw [← hswap]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  rintro ⟨a, b⟩ _
  rcases lt_trichotomy a b with h | h | h
  · simp [h, h.ne, not_lt.mpr h.le]
  · simp [h]
  · simp [h, h.ne', not_lt.mpr h.le]

namespace Projection

open Matrix Capacity.Edge

variable {n : Type} [Fintype n]

/-- Orthogonal projections on one common real coordinate space. -/
abbrev Assignment (n : Type) [Fintype n] := {P : Matrix n n ℝ // IsProjection P}

def rank (P : Assignment n) : ℝ := tau P.val

def overlap (P Q : Assignment n) : ℝ := tau (P.val * Q.val)

theorem overlap_eq (P Q : Assignment n) : overlap P Q = sqNorm (P.val * Q.val) := by
  rw [overlap, sqNorm, transpose_mul, P.property.1, Q.property.1]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc P.val, P.property.2]
  unfold tau
  rw [trace_mul_comm Q.val, Matrix.mul_assoc, Q.property.2]

theorem sqNorm_nonneg (M : Matrix n n ℝ) : 0 ≤ sqNorm M := by
  unfold sqNorm tau
  apply div_nonneg _ (Nat.cast_nonneg _)
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, transpose_apply]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem overlap_nonneg (P Q : Assignment n) : 0 ≤ overlap P Q := by
  rw [overlap_eq]
  exact sqNorm_nonneg _

variable [DecidableEq n] [Nonempty n]

/-- The diagonal contributes one normalized rank per occurrence because each
matrix is an orthogonal projection. -/
theorem clique_error [Fintype T] [LinearOrder T] {f : T → V}
    (hf : Function.Injective f) (Y : V → Assignment n) :
    sqNorm ((∑ t, (Y (f t)).val) - 1) =
      1 - (∑ t, rank (Y (f t))) + 2 * loss (clique f) overlap Y := by
  let S := ∑ t, (Y (f t)).val
  have ht : Sᵀ = S := by simp only [S, transpose_sum, (Y _).property.1]
  have hs : (S - 1)ᵀ * (S - 1) = S * S - S - S + 1 := by
    rw [transpose_sub, transpose_one, ht]
    noncomm_ring
  have hn : (Fintype.card n : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hexp : sqNorm (S - 1) = tau (S * S) - 2 * tau S + 1 := by
    rw [sqNorm, hs]
    simp only [tau, trace_add, trace_sub, trace_one]
    rw [add_div, div_self hn]
    ring
  have htrace : tau S = ∑ t, rank (Y (f t)) := by
    simp only [S, rank, tau, trace_sum, div_eq_mul_inv, Finset.sum_mul]
  have hprod : tau (S * S) = ∑ a, ∑ b, overlap (Y (f a)) (Y (f b)) := by
    simp only [S, Finset.sum_mul, Finset.mul_sum, overlap, tau, trace_sum, div_eq_mul_inv, Finset.sum_mul]
    rw [Finset.sum_comm]
  have he := triangle (fun a b => overlap (Y (f a)) (Y (f b)))
    (fun a b => congrArg (fun x : ℝ => x / Fintype.card n)
      (trace_mul_comm (Y (f a)).val (Y (f b)).val))
  have hd (P : Assignment n) : overlap P P = rank P := by
    rw [overlap, P.property.2, rank]
  simp only [hd] at he
  rw [hexp, hprod, htrace, he, loss_clique hf]
  ring

variable [Fintype J] [Fintype T]

/-- Total normalized squared errors of the clique sums and all forbidden products. -/
def residual (p : J × T → I) (E : Finset (Edge (I ⊕ W))) (Y : I ⊕ W → Assignment n) : ℝ :=
  (∑ j, sqNorm ((∑ t, (Y (.inl (p (j,t)))).val) - 1)) + loss E overlap Y

omit [Nonempty n] in
theorem residual_nonneg (p : J × T → I) (E : Finset (Edge (I ⊕ W)))
    (Y : I ⊕ W → Assignment n) : 0 ≤ residual p E Y :=
  add_nonneg (Finset.sum_nonneg fun _ _ => sqNorm_nonneg _)
    (Finset.sum_nonneg fun _ _ => overlap_nonneg _ _)

omit [Nonempty n] in
theorem loss_le_residual (p : J × T → I) (E : Finset (Edge (I ⊕ W)))
    (Y : I ⊕ W → Assignment n) : loss E overlap Y ≤ residual p E Y :=
  le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sqNorm_nonneg _)

/-- Write the ports of each clique in the order used to orient its edges.
The orientations need only agree on edges shared by two cliques. -/
def cliqueEdges [LinearOrder T] (p : J × T → I) (W : Type) (j : J) :
    Finset (Edge (I ⊕ W)) := clique (fun t => Sum.inl (p (j,t)))

theorem residual_eq [LinearOrder T] {p : J × T → I}
    (hi : ∀ j, Function.Injective fun t => p (j,t))
    (E : Finset (Edge (I ⊕ W))) (hE : ∀ j, cliqueEdges p W j ⊆ E)
    (Y : I ⊕ W → Assignment n) :
    residual p E Y = defect p E (coefficient (cliqueEdges p W)) (Fintype.card J)
      rank overlap Y := by
  rw [defect_eq p E _ hE]
  unfold residual
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : Function.Injective (fun t => (Sum.inl (p (j,t)) : I ⊕ W)) :=
    fun _ _ he => hi j (Sum.inl.inj he)
  exact clique_error h Y

/-- A bound for the sum of the old readouts yields the scalar-core pressure
inequality with one common positive price for each of the two kinds of pair.
The only input about the test is the bound on its original graph. -/
theorem pressure [Fintype W] [LinearOrder T] {p : J × T → I}
    (hp : Function.Surjective p) (hi : ∀ j, Function.Injective fun t => p (j,t))
    (E : Finset (Edge (I ⊕ W))) (hE : ∀ j, cliqueEdges p W j ⊆ E)
    {u K : ℝ} (h : ∀ Y : I ⊕ W → Assignment n,
      readout rank Y ≤ u + K * residual p E Y)
    {η σ κ : ℝ} (hη : 0 ≤ η) (hσ : 0 ≤ σ) (hpay : K * σ ≤ η)
    (hprice : (1 + 2 * (Fintype.card J : ℝ)) * η ≤ κ)
    (X : (J × T) ⊕ W → Assignment n) :
    η * (coreRank rank X - Fintype.card J) + σ * (readout rank X - u) -
      κ * loss (edges p E) overlap X ≤ 0 := by
  have hb : ReadoutBound p E (coefficient (cliqueEdges p W)) (Fintype.card J)
      (rank (n := n)) overlap u K := by
    intro Y
    rw [← residual_eq hi E hE Y]
    exact ⟨residual_nonneg p E Y, h Y⟩
  have hc : 0 ≤ 1 + 2 * (Fintype.card J : ℝ) :=
    add_nonneg zero_le_one (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
  exact hb.pressure hp overlap_nonneg hc (fun e _ => coefficient_le _ e)
    hη hσ hpay hprice X

/-- Each anchor carries its own readout. Local rank bounds can be summed
without first rounding the anchors to an exactly orthogonal partition. -/
theorem readout_of_anchors [LinearOrder T] {p : J × T → I}
    (hi : ∀ j, Function.Injective fun t => p (j,t)) (a : J)
    (E : Finset (Edge (I ⊕ T))) (ha : cliqueEdges p T a ⊆ E)
    {u K : ℝ} (hu : 0 ≤ u) (Y : I ⊕ T → Assignment n)
    (h : ∀ t, rank (Y (.inr t)) ≤ u * rank (Y (.inl (p (a,t)))) + K * residual p E Y) :
    readout rank Y ≤ u + (2 * u + (Fintype.card T : ℝ) * K) * residual p E Y := by
  have hinj : Function.Injective (fun t => (Sum.inl (p (a,t)) : I ⊕ T)) :=
    fun _ _ he => hi a (Sum.inl.inj he)
  have hc := clique_error hinj Y
  have hl : loss (cliqueEdges p T a) overlap Y ≤ residual p E Y :=
    (Finset.sum_le_sum_of_subset_of_nonneg ha
      (fun _ _ _ => overlap_nonneg _ _)).trans (loss_le_residual p E Y)
  have hr : (∑ t, rank (Y (.inl (p (a,t))))) ≤ 1 + 2 * residual p E Y := by
    change sqNorm _ = 1 - (∑ t, rank (Y (.inl (p (a,t))))) +
      2 * loss (cliqueEdges p T a) overlap Y at hc
    have hz := (sqNorm_nonneg _).trans_eq hc
    linarith only [hz, hl]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun t _ => h t)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left hr hu]

omit [DecidableEq n] [Nonempty n] in
private theorem sqNorm_sub_le (M N : Matrix n n ℝ) :
    sqNorm (M - N) ≤ 2 * sqNorm M + 2 * sqNorm N := by
  have h := sqNorm_nonneg (M + N)
  simp only [sqNorm, transpose_sub, transpose_add, sub_mul, mul_sub, add_mul, mul_add,
    tau, trace_add, trace_sub, add_div, sub_div] at h ⊢
  linarith only [h]

omit [DecidableEq n] [Nonempty n] [Fintype T] in
private theorem sqNorm_sum_le (s : Finset T) (M : T → Matrix n n ℝ) :
    sqNorm (∑ t ∈ s, M t) ≤ (s.card : ℝ) * ∑ t ∈ s, sqNorm (M t) := by
  have he (N : Matrix n n ℝ) :
      sqNorm N = (∑ i, ∑ j, (N j i)^2) / (Fintype.card n : ℝ) := by
    simp only [sqNorm, tau, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, transpose_apply,
      pow_two]
  simp only [he, div_eq_mul_inv, ← Finset.sum_mul, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  rw [Finset.sum_comm (s := s), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.sum_comm (s := s), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  simpa [Matrix.sum_apply] using
    Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun t => M t j i)

omit [Nonempty n] in
private theorem orthogonal_split (P : Assignment n) (M : Matrix n n ℝ) :
    sqNorm M = sqNorm (P.val * M) + sqNorm ((1 - P.val) * M) := by
  have h : (P.val * M)ᵀ * (P.val * M) + ((1 - P.val) * M)ᵀ * ((1 - P.val) * M) =
      Mᵀ * M := by
    simp only [transpose_mul, transpose_sub, transpose_one, P.property.1]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc P.val, P.property.2,
      Matrix.mul_assoc Mᵀ (1 - P.val), ← Matrix.mul_assoc (1 - P.val),
      (complement_projection _ P.property).2]
    noncomm_ring
  simpa only [sqNorm, tau, trace_add, add_div] using
    congrArg (fun N => tau N) h.symm

omit [Nonempty n] in
private theorem right_contract (M : Matrix n n ℝ) (P : Assignment n) :
    sqNorm (M * P.val) ≤ sqNorm M := by
  have ht (U : Matrix n n ℝ) : sqNorm U = sqNorm Uᵀ := by
    rw [sqNorm, sqNorm, transpose_transpose, tau, tau, trace_mul_comm]
  rw [ht (M * P.val), transpose_mul, P.property.1, ht M]
  exact (le_add_of_nonneg_right (sqNorm_nonneg _)).trans_eq (orthogonal_split P Mᵀ).symm

omit [Nonempty n] in
/-- A readout Z supported approximately on both A and P can have at most
their overlap in rank, up to squared support errors. -/
theorem rank_le_overlap (Z A P : Assignment n) :
    rank Z ≤ overlap P A + 3 * sqNorm ((1 - A.val) * Z.val) +
      2 * sqNorm ((1 - P.val) * Z.val) := by
  have hz : rank Z = sqNorm Z.val := by rw [sqNorm, Z.property.1, Z.property.2, rank]
  have hpa : sqNorm (P.val * (A.val * Z.val)) ≤ overlap P A := by
    rw [← Matrix.mul_assoc, overlap_eq]
    exact right_contract _ _
  have hsub := sqNorm_sub_le ((1 - P.val) * Z.val) ((1 - P.val) * ((1 - A.val) * Z.val))
  rw [show (1 - P.val) * Z.val - (1 - P.val) * ((1 - A.val) * Z.val) =
    (1 - P.val) * (A.val * Z.val) by noncomm_ring] at hsub
  have hcp : sqNorm ((1 - P.val) * ((1 - A.val) * Z.val)) ≤ sqNorm ((1 - A.val) * Z.val) :=
    (le_add_of_nonneg_left (sqNorm_nonneg _)).trans_eq (orthogonal_split P _).symm
  linarith only [hz, hpa, hsub, hcp, orthogonal_split A Z.val, orthogonal_split P (A.val * Z.val)]

/-- A readout is joined to every other vertex of the designated clique.
The direction of an edge does not affect its overlap. -/
def Attached (p : J × T → I) (E : Finset (Edge (I ⊕ W))) (w : W) (j : J) (b : T) : Prop :=
  ∀ t, t ≠ b → (Sum.inl (p (j,t)), Sum.inr w) ∈ E ∨ (Sum.inr w, Sum.inl (p (j,t))) ∈ E

omit [Nonempty n] in
private theorem support_of_clique (P : T → Assignment n) (Z : Assignment n) (b : T)
    {D : ℝ} (hd : 0 ≤ D)
    (h : ∀ t, t ≠ b → sqNorm ((P t).val * Z.val) ≤ D)
    (hpart : sqNorm ((∑ t, (P t).val) - 1) ≤ D) :
    sqNorm ((1 - (P b).val) * Z.val) ≤ (2 * (Fintype.card T : ℝ)^2 + 2) * D := by
  classical
  let s := Finset.univ.erase b
  have he (t : T) (ht : t ∈ s) : sqNorm ((P t).val * Z.val) ≤ D :=
    h t (Finset.mem_erase.mp ht).1
  have hsum : sqNorm (∑ t ∈ s, (P t).val * Z.val) ≤ (Fintype.card T : ℝ)^2 * D := by
    apply (sqNorm_sum_le s (fun t => (P t).val * Z.val)).trans
    have hcard : (s.card : ℝ) ≤ (Fintype.card T : ℝ) := Nat.cast_le.mpr s.card_le_univ
    have h1 := Finset.sum_le_card_nsmul s (fun t => sqNorm ((P t).val * Z.val)) D he
    rw [nsmul_eq_mul] at h1
    rw [pow_two, mul_assoc]
    exact mul_le_mul hcard (h1.trans (mul_le_mul_of_nonneg_right hcard hd))
      (Finset.sum_nonneg fun _ _ => sqNorm_nonneg _) (Nat.cast_nonneg _)
  have hclique : sqNorm (((∑ t, (P t).val) - 1) * Z.val) ≤ D := by
    exact (right_contract _ Z).trans hpart
  have hsplit : (1 - (P b).val) * Z.val =
      (∑ t ∈ s, (P t).val * Z.val) - ((∑ t, (P t).val) - 1) * Z.val := by
    rw [← Finset.sum_mul, ← Finset.add_sum_erase Finset.univ (fun t => (P t).val)
      (Finset.mem_univ b)]
    change _ = (∑ t ∈ s, (P t).val) * Z.val -
      ((P b).val + (∑ t ∈ s, (P t).val) - 1) * Z.val
    noncomm_ring
  rw [hsplit]
  refine (sqNorm_sub_le _ _).trans ?_
  linarith only [hsum, hclique]

omit [Nonempty n] in
private theorem clique_le_residual (p : J × T → I) (E : Finset (Edge (I ⊕ W)))
    (Y : I ⊕ W → Assignment n) (j : J) :
    sqNorm ((∑ t, (Y (.inl (p (j,t)))).val) - 1) ≤ residual p E Y := by
  let d (k : J) := sqNorm ((∑ t, (Y (.inl (p (k,t)))).val) - 1)
  have he : 0 ≤ loss E overlap Y := Finset.sum_nonneg fun _ _ => overlap_nonneg _ _
  have hc : d j ≤ ∑ k, d k :=
    Finset.single_le_sum (f := d) (fun _ _ => sqNorm_nonneg _) (Finset.mem_univ j)
  exact hc.trans (le_add_of_nonneg_right he)

omit [Nonempty n] in
private theorem overlap_le_residual (p : J × T → I) (E : Finset (Edge (I ⊕ W)))
    (Y : I ⊕ W → Assignment n) (x y : I ⊕ W) (h : (x,y) ∈ E ∨ (y,x) ∈ E) :
    overlap (Y x) (Y y) ≤ residual p E Y := by
  have hl (e : Edge (I ⊕ W)) (he : e ∈ E) : overlap (Y e.1) (Y e.2) ≤ loss E overlap Y :=
    Finset.single_le_sum (s := E) (f := fun e : Edge (I ⊕ W) => overlap (Y e.1) (Y e.2))
      (fun z _ => overlap_nonneg (Y z.1) (Y z.2)) he
  apply le_trans _ (loss_le_residual p E Y)
  rcases h with h | h
  · exact hl (x,y) h
  · have hs : overlap (Y x) (Y y) = overlap (Y y) (Y x) :=
      congrArg (fun r : ℝ => r / Fintype.card n) (trace_mul_comm (Y x).val (Y y).val)
    exact hs.trans_le (hl (y,x) h)

omit [Nonempty n] in
theorem Attached.support {p : J × T → I} {E : Finset (Edge (I ⊕ W))}
    {w : W} {j : J} {b : T} (h : Attached p E w j b) (Y : I ⊕ W → Assignment n) :
    sqNorm ((1 - (Y (.inl (p (j,b)))).val) * (Y (.inr w)).val) ≤
      (2 * (Fintype.card T : ℝ)^2 + 2) * residual p E Y := by
  refine support_of_clique (fun t => Y (.inl (p (j,t)))) (Y (.inr w)) b
    (residual_nonneg p E Y) ?_ (clique_le_residual p E Y j)
  intro t ht
  rw [← overlap_eq]
  exact overlap_le_residual p E Y (.inl (p (j,t))) (.inr w) (h t ht)

omit [Nonempty n] in
/-- Joining each readout to two cliques turns a paid anchor/answer overlap
into the rank of a separate projection. -/
theorem readout_rank {p : J × T → I} {E : Finset (Edge (I ⊕ W))}
    {w : W} {j k : J} {a b : T} (ha : Attached p E w j a) (hb : Attached p E w k b)
    (Y : I ⊕ W → Assignment n) :
    rank (Y (.inr w)) ≤ overlap (Y (.inl (p (k,b)))) (Y (.inl (p (j,a)))) +
      (10 * (Fintype.card T : ℝ)^2 + 10) * residual p E Y := by
  apply (rank_le_overlap _ (Y (.inl (p (j,a)))) (Y (.inl (p (k,b))))).trans
  linarith only [ha.support Y, hb.support Y]

/-- From a local bound on each anchor/answer overlap to the expanded graph.
All costs in the hypothesis use the original graph and its original cliques.
The final bound holds for arbitrary orthogonal projections at the copies. -/
theorem pressure_of_anchor_overlaps [LinearOrder T] {p : J × T → I}
    (hp : Function.Surjective p) (hi : ∀ j, Function.Injective fun t => p (j,t))
    (E : Finset (Edge (I ⊕ T))) (hE : ∀ j, cliqueEdges p T j ⊆ E)
    (a : J) (k : T → J) (b : T → T)
    (ha : ∀ t, Attached p E t a t) (hb : ∀ t, Attached p E t (k t) (b t))
    {u K : ℝ} (hu : 0 ≤ u) (h : ∀ (Y : I ⊕ T → Assignment n) (t : T),
      overlap (Y (.inl (p (k t,b t)))) (Y (.inl (p (a,t)))) ≤
        u * rank (Y (.inl (p (a,t)))) + K * residual p E Y)
    {η σ κ : ℝ} (hη : 0 ≤ η) (hσ : 0 ≤ σ)
    (hpay : (2 * u + (Fintype.card T : ℝ) *
      (K + (10 * (Fintype.card T : ℝ)^2 + 10))) * σ ≤ η)
    (hprice : (1 + 2 * (Fintype.card J : ℝ)) * η ≤ κ)
    (X : (J × T) ⊕ T → Assignment n) :
    η * (coreRank rank X - Fintype.card J) + σ * (readout rank X - u) -
      κ * loss (edges p E) overlap X ≤ 0 := by
  refine pressure hp hi E hE ?_ hη hσ hpay hprice X
  intro Y
  refine readout_of_anchors hi a E (hE a) hu Y ?_
  intro t
  refine (readout_rank (ha t) (hb t) Y).trans ?_
  rw [add_mul K, ← add_assoc]
  exact add_le_add_left (h Y t) _

omit [DecidableEq n] [Nonempty n] in
/-- On exact equal-rank witnesses the expanded pressure is just the readout
slope times the difference between the finite readout value v and its limit u. -/
theorem pressure_witness [Nonempty T] (p : J × T → I)
    (E : Finset (Edge (I ⊕ T))) (Y : I ⊕ T → Assignment n)
    {v : ℝ} (hcore : ∀ i, rank (Y (.inl i)) = 1 / Fintype.card T)
    (hread : ∀ t, rank (Y (.inr t)) = v / Fintype.card T)
    (hz : ∀ e ∈ E, overlap (Y e.1) (Y e.2) = 0) :
    ∃ X : (J × T) ⊕ T → Assignment n,
      (∀ c, rank (X (.inl c)) = 1 / Fintype.card T) ∧
      (∀ t, rank (X (.inr t)) = v / Fintype.card T) ∧
      (∀ e ∈ edges p E, overlap (X e.1) (X e.2) = 0) ∧
      ∀ η σ κ u : ℝ, η * (coreRank rank X - Fintype.card J) +
        σ * (readout rank X - u) - κ * loss (edges p E) overlap X = σ * (v - u) := by
  obtain ⟨X, hc, hr, he, hsum, htotal, hzero⟩ := lift_exact p E rank overlap Y hcore hz
  refine ⟨X, hc, fun t => (congrArg rank (hr t)).trans (hread t), he, ?_⟩
  have hn : (Fintype.card T : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h1 : coreRank rank X = (Fintype.card J : ℝ) := by
    rw [hsum, Fintype.card_prod, Nat.cast_mul, mul_assoc, mul_one_div, div_self hn, mul_one]
  have h2 : readout rank X = v := by
    rw [htotal, readout]
    simp only [hread, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc',
      mul_comm (Fintype.card T : ℝ) v, mul_div_cancel_right₀ v hn]
  intro η σ κ u
  rw [h1, h2, hzero, sub_self, mul_zero, mul_zero, zero_add, sub_zero]

end Projection

end Networks.Expansion

#print axioms Networks.Expansion.max_representative
#print axioms Networks.Expansion.lift_exact
#print axioms Networks.Expansion.ReadoutBound.pressure
#print axioms Networks.Expansion.Projection.pressure
#print axioms Networks.Expansion.Projection.readout_of_anchors
#print axioms Networks.Expansion.Projection.readout_rank
#print axioms Networks.Expansion.Projection.pressure_of_anchor_overlaps
#print axioms Networks.Expansion.Projection.pressure_witness
