import Networks.DoveVector

/-! The normalized affine reduction for nonnegative support directions.
The support function is written as a supremum, so boundedness in the
unit cube suffices and attainment of the supremum is unnecessary. -/

noncomputable section

namespace Networks.Dove

open Capacity.Edge Expansion.Projection
open scoped Matrix.Norms.Frobenius

variable {d n : ℕ} {V J Q W : Type}

def supportValue (K : Set (Fin d → ℝ)) (s : Fin d → ℝ) : ℝ :=
  sSup ((fun x => ∑ j, s j * x j) '' K)

theorem supportValue_bounds {K : Set (Fin d → ℝ)} (hne : K.Nonempty)
    (hc : ∀ x ∈ K, ∀ j, 0 ≤ x j ∧ x j ≤ 1) {s : Fin d → ℝ} (hs : ∀ j, 0 ≤ s j) :
    0 ≤ supportValue K s ∧ supportValue K s ≤ ∑ j, s j ∧
    ∀ x ∈ K, ∑ j, s j * x j ≤ supportValue K s := by
  let f (x : Fin d → ℝ) := ∑ j, s j * x j
  have hb : ∀ y ∈ f '' K, y ≤ ∑ j, s j := by
    rintro _ ⟨x,hx,rfl⟩
    exact Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (hs j) (hc x hx j).2
  have hu (x) (hx : x ∈ K) : f x ≤ supportValue K s :=
    le_csSup (show BddAbove (f '' K) from ⟨_,hb⟩) (Set.mem_image_of_mem f hx)
  obtain ⟨x,hx⟩ := hne
  exact ⟨(Finset.sum_nonneg fun j _ => mul_nonneg (hs j) (hc x hx j).1).trans (hu x hx),
    csSup_le ⟨f x,x,hx,rfl⟩ hb, hu⟩

def PVM [Fintype Q] [Fintype W] (T : Graph.QuestionTest Q W)
    (F : W → Assignment (Fin n)) : Prop :=
  (∀ q, ∑ i ∈ T.occurrences q, (F i).val = 1) ∧
  ∀ i j, T.question i = T.question j → i ≠ j → (F i).val * (F j).val = 0

def loss [Fintype Q] [Fintype W] (T : Graph.QuestionTest Q W)
    (F : W → Assignment (Fin n)) : ℝ :=
  ∑ e ∈ T.forbidden, overlap (F e.1) (F e.2)

theorem defect_of_pvm [Fintype Q] [Fintype W] {T : Graph.QuestionTest Q W}
    {F : W → Assignment (Fin n)} (h : PVM T F) : T.defect F = loss T F := by
  simp [Graph.QuestionTest.defect, loss, h.1, sqNorm, tau]

variable [Fintype J] (S : MatrixBody.System d V J) {K : Set (Fin d → ℝ)}

def normalizedError (X : V → Mat n) : ℝ :=
  ∑ j, sqNorm ((S.residual j).eval X)

theorem defect_normalization (X : V → Mat n) :
    S.defect X = (n : ℝ) * normalizedError S X := by
  simp only [MatrixBody.System.defect, normalizedError, Finset.mul_sum,
    frobenius_norm_sq_eq_dim_mul_sqNorm]

def SupportBound (K : Set (Fin d → ℝ)) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ∀ X : V → Mat n, S.Valid X →
    ∀ s : Fin d → ℝ, (∀ j, 0 ≤ s j) →
      ∑ j, s j * tau (X (S.reward j)) ≤
        supportValue K s + C * (∑ j, s j) * normalizedError S X

def Approximates (K : Set (Fin d → ℝ)) : Prop :=
  ∀ x ∈ K, ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧ ∃ X : V → Mat n, S.Valid X ∧
    normalizedError S X < ε ∧ ∀ j, |tau (X (S.reward j)) - x j| < ε

theorem positive_of_support (hk : K.Nonempty) (h : SupportBound S K) :
    S.PositiveStable K := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,fun n hn X hx s H hs hH => ?_⟩
  have hsup : supportValue K s ≤ H := by
    apply csSup_le (hk.image _)
    rintro _ ⟨x,hx,rfl⟩
    exact hH x hx
  have h' := (h n hn X hx s hs).trans (add_le_add_left hsup _)
  simp only [tau, Fintype.card_fin, ← mul_div_assoc, ← Finset.sum_div] at h'
  rw [div_le_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)] at h'
  rw [defect_normalization]
  linarith only [h']

theorem approaches_of_normalized (ha : Approximates S K) (x) (hx : x ∈ K) :
    S.Approaches x := by
  intro ε hε
  obtain ⟨n,hn,X,hv,hd,hr⟩ := ha x hx ε hε
  refine ⟨n,hn,X,hv,?_,fun j => ?_⟩
  · rw [defect_normalization, mul_comm ε]
    exact mul_le_mul_of_nonneg_left hd.le (Nat.cast_nonneg _)
  · simpa only [tau, Fintype.card_fin] using (hr j).le

variable [Fintype V] [DecidableEq V] [NeZero d]

/-- Every approximate point is realized simultaneously in all coordinates.
The support inequality holds for the same finite questions and every
nonnegative direction, including directions with zero coordinates. -/
theorem affine (hk : K.Nonempty) (h : SupportBound S K) (ha : Approximates S K) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ s : Fin d → ℝ, (∀ j, 0 ≤ s j) →
      ∀ n : ℕ, 0 < n → ∀ F, PVM (n := n) S.compiled F →
        ∑ j, s j * rank (F (S.answer j)) ≤
          supportValue K s / 3 + (∑ j, s j) * C * loss S.compiled F) ∧
    (∀ x ∈ K, ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧ ∃ F, PVM (n := n) S.compiled F ∧
      loss S.compiled F < ε ∧ ∀ j, |rank (F (S.answer j)) - x j / 3| < ε) := by
  have hw := approaches_of_normalized S ha
  have hc := fun x hx => S.approaches_in_cube (hw x hx)
  obtain ⟨C,hC,hprice⟩ := S.compiled_price (positive_of_support S hk h)
  refine ⟨⟨C,hC,fun s hs n hn F hf => ?_⟩, ?_⟩
  · obtain ⟨h0,h1,hu⟩ := supportValue_bounds hk hc hs
    rw [← defect_of_pvm hf]
    exact hprice s _ hs h0 h1 hu n hn F
  · intro x hx ε hε
    obtain ⟨n,hn,F,hp,ho,hd,hr⟩ := S.compiled_approaches hw x hx ε hε
    have hf : PVM S.compiled F := ⟨hp,ho⟩
    exact ⟨n,hn,F,hf,by rwa [← defect_of_pvm hf],hr⟩

#print axioms affine

end Networks.Dove
