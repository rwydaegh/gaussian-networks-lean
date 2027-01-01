import Networks.PackingPartition
import Networks.PackingResidual
import Networks.PackingCross
import Networks.PackingCrossSum

/-! Recover measurements jointly for all questions, without changing the
ambient dimension. Each forbidden comparison is charged to its endpoints.
The selected answers are read from the same measurements. -/

noncomputable section
namespace Networks.Packing

open Expansion.Projection Capacity.Edge

variable {Q R : Type} {A : Q → Type} {k d n : ℕ}

namespace Test

variable [Fintype Q] [Fintype R] (S : Test Q A k)
    (b : R → (x : Q) × A x) (Y : Vertex Q R k → Assignment (Fin n))

theorem attached_anchor (j : R) (t : Slot k) :
    Attached id (S.edges b) (t,j) ((b j).1,none) t := by
  intro u hu
  exact Or.inl ((S.mem_edges b _ _).mpr (Or.inr (Or.inl ⟨t,j,u,hu,rfl,rfl⟩)))

theorem attached_answer (j : R) (t : Slot k) :
    Attached id (S.edges b) (t,j) ((b j).1,some t) (S.color (b j).1 (b j).2).castSucc := by
  intro s hs
  exact Or.inl ((S.mem_edges b _ _).mpr (Or.inr (Or.inr ⟨t,j,s,hs,rfl,rfl⟩)))

/-- The selected answer is measured in each copy. Its total rank may
exceed the recovered rank only by a multiple of the graph residual. -/
theorem readout_le (j : R) {K : ℝ} (hK : 0 ≤ K) (U : Slot k → Assignment (Fin n))
    (hU : ∀ t, sqNorm ((U t).val - (Y (.inl (S.answer (b j).1 t (b j).2))).val *
      (Y (.inl (anchor (b j).1 t))).val) ≤ K * S.localD b Y (b j).1) :
    (∑ t, rank (Y (.inr (t,j)))) ≤ (∑ t, rank (U t)) +
      (((k+1 : ℕ) : ℝ) * (3 * (4 * ((k+1 : ℕ) : ℝ)^2 + 4 + K))) *
        residual id (S.edges b) Y := by
  let D := residual id (S.edges b) Y
  let C := 3 * (4 * ((k+1 : ℕ) : ℝ)^2 + 4 + K)
  have hp (t : Slot k) : rank (Y (.inr (t,j))) ≤ rank (U t) + C * D := by
    let W := Y (.inr (t,j))
    let P := Y (.inl (S.answer (b j).1 t (b j).2))
    let Z := Y (.inl (anchor (b j).1 t))
    have ha : sqNorm ((1 - Z.val) * W.val) ≤ (2 * ((k+1 : ℕ) : ℝ)^2 + 2) * D := by
      simpa only [Slot, Fintype.card_fin] using! (S.attached_anchor b j t).support Y
    have hc : sqNorm ((1 - P.val) * W.val) ≤ (2 * ((k+1 : ℕ) : ℝ)^2 + 2) * D := by
      simpa only [Slot, Fintype.card_fin] using! (S.attached_answer b j t).support Y
    have hr : sqNorm ((U t).val - P.val * Z.val) ≤ K * D :=
      (hU t).trans (mul_le_mul_of_nonneg_left (S.localD_le_residual b Y _) hK)
    refine (rank_readout W Z P (U t)).trans ?_
    unfold C
    linarith only [ha, hc, hr]
  refine (Finset.sum_le_sum (fun t _ => hp t)).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Fintype.card_fin, ← mul_assoc]

/-- All forbidden pairs, including comparisons in either orientation, are
controlled by two endpoint defects and the outgoing comparison edges. -/
theorem loss_recovered [∀ x, Fintype (A x)] (hd : S.Degree d)
    {K : ℝ} (hK : 0 ≤ K) (U : ∀ x, Slot k → A x → Assignment (Fin n))
    (F : ∀ x, A x → Assignment (Fin n))
    (hs : ∀ x a, (F x a).val = ∑ t, (U x t a).val)
    (hr : ∀ x t a, sqNorm ((U x t a).val - (Y (.inl (S.answer x t a))).val *
      (Y (.inl (anchor x t))).val) ≤ K * S.localD b Y x) :
    S.loss F ≤ ((k : ℝ)^2 * (((k+1 : ℕ) : ℝ)^2 * (3 * (K+1))) * (2 * d)) *
      residual id (S.edges b) Y := by
  rw [← S.sum_localD b Y]
  apply S.loss_le_of_pairs hd F _ (S.localD_nonneg b Y) (by positivity)
  intro x y hxy a c hac
  refine cross_overlap (K := K) (D := S.localD b Y x) (D' := S.localD b Y y)
    (fun t => U x t a) (fun u => U y u c)
    (fun t => Y (.inl (S.answer x t a))) (fun u => Y (.inl (S.answer y u c)))
    (fun t => Y (.inl (anchor x t))) (fun u => Y (.inl (anchor y u))) (F x a) (F y c)
    (hs x a) (hs y c) (S.localD_nonneg b Y y)
    (fun t => hr x t a) (fun u => hr y u c) ?_ ?_
  · intro t u htu
    exact S.edge_le_localD b Y (v := anchor x t) (w := anchor y u)
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨x,y,t,u,hxy,htu,rfl,rfl⟩))))
  · intro t
    exact S.edge_le_localD b Y (v := S.answer x t a) (w := S.answer y t c)
      (Or.inr (Or.inr (Or.inr (Or.inr ⟨x,y,t,a,c,hxy,hac,rfl,rfl⟩))))

end Test

/-- A single positive constant works in every finite dimension, for every
number of questions and selected coordinates, with the given palette and
directed degree bounds. -/
theorem recovery (k d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Q R : Type} [Fintype Q] [Fintype R]
      {A : Q → Type} [∀ x, Fintype (A x)] [∀ x, Nonempty (A x)]
      (S : Test Q A k) (b : R → (x : Q) × A x), S.Degree d →
      ∀ {n : ℕ}, 0 < n → ∀ Y : Vertex Q R k → Assignment (Fin n),
      ∃ F : ∀ x, A x → Assignment (Fin n), PVM F ∧
        S.loss F ≤ C * residual id (S.edges b) Y ∧
        ∀ j, (∑ t, rank (Y (.inr (t,j)))) ≤ rank (F (b j).1 (b j).2) +
          C * residual id (S.edges b) Y := by
  obtain ⟨K,hK,hpart⟩ := partition k
  let L : ℝ := ((k+1 : ℕ) : ℝ)
  let c₁ := (k : ℝ)^2 * (L^2 * (3 * (K+1))) * (2 * (d : ℝ))
  let c₂ := L * (3 * (4 * L^2 + 4 + K))
  have hL : 0 < L := by unfold L; positivity
  have hc₁ : 0 ≤ c₁ := by unfold c₁; positivity
  have hc₂ : 0 ≤ c₂ := by unfold c₂; positivity
  refine ⟨c₁ + c₂ + 1, by positivity, ?_⟩
  intro Q R _ _ A _ _ S b hd n hn Y
  choose U hsum horth hclose using fun x => hpart hn _ _ _ _ (S.local_bounds b Y x)
  choose F heq hrank hcomplete hpair using fun x => aggregate (U x) (hsum x) (horth x)
  have hD := residual_nonneg id (S.edges b) Y
  refine ⟨F, ⟨hcomplete,hpair⟩, ?_, ?_⟩
  · have hl : S.loss F ≤ c₁ * residual id (S.edges b) Y :=
      S.loss_recovered b Y hd hK U F heq hclose
    exact hl.trans (mul_le_mul_of_nonneg_right (by linarith only [hc₂]) hD)
  · intro j
    rw [hrank]
    have hr : (∑ t, rank (Y (.inr (t,j)))) ≤
        (∑ t, rank (U (b j).1 t (b j).2)) + c₂ * residual id (S.edges b) Y :=
      S.readout_le b Y j hK (fun t => U (b j).1 t (b j).2)
        (fun t => hclose (b j).1 t (b j).2)
    exact hr.trans (add_le_add_right (mul_le_mul_of_nonneg_right
      (by linarith only [hc₁]) hD) _)

end Networks.Packing
