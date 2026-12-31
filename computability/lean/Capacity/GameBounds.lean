import Capacity.GameScore
import Capacity.PortAssign
import Capacity.LossExpansion

/-! From the bounded-incidence game to a single projection. The number of
couplings, the penalty weight, and the score gap are uniform over all games. -/

noncomputable section
namespace Capacity

def gameDegree (A d : ℕ) := LossExpansion.degreeBound (Fin A) (Fin d)

abbrev GameColors (A d : ℕ) := Colors (gameDegree A d)

def gameCount (A d s : ℕ) := Fintype.card (GameColors A d) + (s + 1)

def gameConstant (A : ℕ) : ℚ := -1 / A

def gameGap (A : ℕ) (κ value : ℝ) : ℝ := Ports.gapConstant A κ value (42 * A)

theorem gameGap_rat {A : ℕ} {κ value : ℝ} (hA : 0 < A) (hκ : 0 < κ)
    (hv : 0 < value) : ∃ γ : ℚ, 0 < γ ∧ (γ : ℝ) ≤ gameGap A κ value := by
  have hc : 0 < gameGap A κ value :=
    Ports.gapConstant_pos (by positivity) hκ hv (by positivity)
  obtain ⟨γ, hγ, hle⟩ := exists_rat_btwn hc
  exact ⟨γ, by exact_mod_cast hγ, hle.le⟩

namespace PortData

variable {A d s : ℕ} {κ : ℝ} (P : PortData A d κ)

abbrev Sites := LossExpansion.Site P.U (Fin A)
abbrev Edges := LossExpansion.EdgeType P.game P.step

abbrev row : P.Edges → P.Sites := LossExpansion.row
abbrev col : P.Edges → P.Sites := LossExpansion.col
abbrev sign : P.Edges → Bool := LossExpansion.sign
abbrev linear : P.Sites → ℤ := LossExpansion.linear P.step
abbrev weights (i : P.Sites) : ℝ := P.linear i
abbrev Matchings := SignedMatching (gameDegree A d) P.row P.col P.sign

theorem matching_exists : Nonempty P.Matchings :=
  SignedMatching.exists_of_degree (LossExpansion.row_degree P.game P.step)
    (LossExpansion.col_degree P.game P.step)

theorem linear_range (i : P.Sites) : 1 - 2 * (d : ℤ) ≤ P.linear i ∧ P.linear i ≤ 1 := by
  simpa only [Fintype.card_fin] using LossExpansion.linear_range P.step i

theorem points_nonempty : Nonempty (Σ x, P.U x) :=
  ⟨P.game.port (⟨0, P.tests_pos⟩, false)⟩

variable [NeZero A]

theorem sites_pos : 0 < Fintype.card P.Sites := by
  let _ := P.points_nonempty
  exact Fintype.card_pos

theorem score_eq {k : ℕ} (hk : 0 < k) (Q : P.Sites → Matrix (Fin k) (Fin k) ℝ)
    (hQ : ∀ i, Edge.IsProjection (Q i)) :
    RoundBlocks.siteScore (gameConstant A) P.weights P.row P.col P.sign Q =
      -Ports.loss P.game P.move (fun p a => Q (p, a)) / Fintype.card P.Sites := by
  let _ : NeZero k := ⟨hk.ne'⟩
  let _ := P.points_nonempty
  rw [LossExpansion.expand P.game P.step Q hQ]
  simp only [RoundBlocks.siteScore, gameConstant, Rat.cast_div, Rat.cast_neg, Rat.cast_one,
    Rat.cast_natCast, Fintype.card_fin]

theorem zero_score (h : P.Perfect) :
    ∃ k : ℕ, 0 < k ∧ ∃ Q : P.Sites → Matrix (Fin k) (Fin k) ℝ,
      (∀ i, Edge.IsProjection (Q i)) ∧
        RoundBlocks.siteScore (gameConstant A) P.weights P.row P.col P.sign Q = 0 := by
  obtain ⟨k, hk, E, hp, hc, he⟩ := h
  obtain ⟨Q, hQ, hz⟩ := Ports.loss_zero_of_perfect P.game P.move E hp hc he
  refine ⟨k, hk, fun i => Q i.1 i.2, fun i => hQ _ _, ?_⟩
  rw [P.score_eq hk _ (fun i => hQ _ _)]
  simp only [hz, neg_zero, zero_div]

theorem score_nonpos {k : ℕ} (hk : 0 < k) (Q : P.Sites → Matrix (Fin k) (Fin k) ℝ)
    (hQ : ∀ i, Edge.IsProjection (Q i)) :
    RoundBlocks.siteScore (gameConstant A) P.weights P.row P.col P.sign Q ≤ 0 := by
  rw [P.score_eq hk Q hQ]
  exact div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (LossExpansion.loss_nonneg P.game P.step Q hQ)) (Nat.cast_nonneg _)

theorem score_upper {value : ℝ} (hκ : 0 < κ) (hv : 0 < value) (hs : P.Sound value)
    {k : ℕ} (hk : 0 < k) (Q : P.Sites → Matrix (Fin k) (Fin k) ℝ)
    (hQ : ∀ i, Edge.IsProjection (Q i)) :
    RoundBlocks.siteScore (gameConstant A) P.weights P.row P.col P.sign Q ≤
      -gameGap A κ value := by
  let _ : NeZero k := ⟨hk.ne'⟩
  let _ : Nonempty (Fin P.tests) := ⟨⟨0, P.tests_pos⟩⟩
  let _ : ∀ x, Nonempty (P.U x) := fun x => ⟨⟨0, P.copies_pos x⟩⟩
  have hA := NeZero.pos A
  have h := Ports.loss_ge_of_soundness P.game P.move (fun p a => Q (p, a))
    (fun p a => hQ (p, a)) κ value (42 * A) hκ hv (by positivity)
    (P.gap k) (hs k hk) (by simpa only [Fintype.card_fin] using P.budget)
  rw [P.score_eq hk Q hQ, neg_div, neg_le_neg_iff,
    le_div_iff₀ (Nat.cast_pos.mpr P.sites_pos)]
  simpa only [Sites, LossExpansion.Site, Fintype.card_prod, Nat.cast_mul, Fintype.card_fin,
    gameGap] using h

end PortData

/-- Finite choices in the encoding of a game. The two numberings specify
the row/column and coupling conventions of the rational output. -/
structure GameLayout {A d : ℕ} {κ : ℝ} (s : ℕ) (P : PortData A d κ) where
  R : Repetition s (Fintype.card P.Sites) κ
  signs : RegisterSigns P.Sites R.r
  matching : P.Matchings
  index : P.Sites × Fin R.r ≃ Fin (Fintype.card (P.Sites × Fin R.r))
  color : GameColors A d ⊕ (R.S ⊕ Unit) ≃ Fin (gameCount A d s)

namespace GameLayout

variable {A d s : ℕ} {κ : ℝ} [NeZero A] {P : PortData A d κ}

theorem exists_layout_for (R : Repetition s (Fintype.card P.Sites) κ) :
    ∃ L : GameLayout s P, L.R = R := by
  let _ := Fintype.card_pos_iff.mp P.sites_pos
  obtain ⟨w⟩ := R.signs_exist
  obtain ⟨f⟩ := P.matching_exists
  exact ⟨⟨R, w, f, Fintype.equivFin _, Fintype.equivFinOfCardEq
    (by simp only [gameCount, Fintype.card_sum, Fintype.card_coe, R.card, Fintype.card_unit])⟩, rfl⟩

theorem exists_layout (R : Repetition s (Fintype.card P.Sites) κ) :
    Nonempty (GameLayout s P) :=
  ⟨(exists_layout_for (P := P) R).choose⟩

variable (L : GameLayout s P)

theorem r_pos : 0 < L.R.r :=
  lt_of_lt_of_le (Nat.mul_pos (by decide) P.sites_pos) L.R.hr

abbrev dim := Fintype.card (P.Sites × Fin L.R.r)

theorem dim_pos : 0 < L.dim := by
  rw [dim, Fintype.card_prod, Fintype.card_fin]
  exact Nat.mul_pos P.sites_pos L.r_pos

abbrev objective (h : ℕ) {k : ℕ} (W : L.R.Mat P.Sites k) : ℝ :=
  L.R.objective L.signs (gameConstant A) h P.weights L.matching.f Prod.fst W

theorem attain (h : ℕ) (hyes : P.Perfect) :
    ∃ k : ℕ, 0 < k ∧ ∃ W : L.R.Mat P.Sites k, Edge.IsProjection W ∧ L.objective h W = 0 := by
  let _ : NeZero L.R.r := ⟨L.r_pos.ne'⟩
  obtain ⟨k, hk, Q, hQ, hz⟩ := P.zero_score hyes
  obtain ⟨W, hW, he⟩ := L.matching.attain L.R L.signs (gameConstant A) h P.weights Q hQ
  exact ⟨k, hk, W, hW, he.trans hz⟩

theorem nonpos (h : ℕ) (hκ : 0 < κ)
    (hh : 2 * Fintype.card (GameColors A d) * (1 + 3 / Real.sqrt κ) ^ 2 ≤ (h : ℝ) ^ 2)
    {k : ℕ} (hk : 0 < k) (W : L.R.Mat P.Sites k) (hW : Edge.IsProjection W) :
    L.objective h W ≤ 0 := by
  let _ : NeZero L.R.r := ⟨L.r_pos.ne'⟩
  exact L.matching.upper L.R L.signs (gameConstant A) h P.weights hκ hh
    LossExpansion.row_ne_col (P.score_nonpos hk) W hW

theorem upper (h : ℕ) (hκ : 0 < κ)
    (hh : 2 * Fintype.card (GameColors A d) * (1 + 3 / Real.sqrt κ) ^ 2 ≤ (h : ℝ) ^ 2)
    {value : ℝ} (hv : 0 < value) (hno : P.Sound value)
    {k : ℕ} (hk : 0 < k) (W : L.R.Mat P.Sites k) (hW : Edge.IsProjection W) :
    L.objective h W ≤ -gameGap A κ value := by
  let _ : NeZero L.R.r := ⟨L.r_pos.ne'⟩
  exact L.matching.upper L.R L.signs (gameConstant A) h P.weights hκ hh
    LossExpansion.row_ne_col (P.score_upper hκ hv hno hk) W hW

end GameLayout
end Capacity
