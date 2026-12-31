import Capacity.GameBounds
import Capacity.Flatten
import Capacity.SingleInput

/-! Rational matrix families from a constant-answer finite game and
expanding actions. The finite relabelings are kept explicit so that an
effective choice can be used in the computability argument. -/

noncomputable section
namespace Capacity
open Nat.Partrec (Code)

namespace GameLayout

variable {A d s : ℕ} {κ : ℝ} {P : PortData A d κ} (L : GameLayout s P)

def U (h : ℕ) : Matrix (Fin L.dim) (Fin L.dim) ℚ :=
  RegisterCode.field L.index h L.R.S.card P.linear L.signs.w

def M (h : ℕ) (j : Fin (gameCount A d s)) : Matrix (Fin L.dim) (Fin L.dim) ℚ :=
  RegisterCode.couplings L.index L.R.ρ L.R.S L.signs.w h L.matching.f (L.color.symm j)

def positive : Fin (gameCount A d s) → Bool :=
  Mixing.penalizedSigns Prod.fst ∘ L.color.symm

def score (h : ℕ) {k : ℕ} (W : Matrix (Fin L.dim × Fin k) (Fin L.dim × Fin k) ℝ) : ℝ :=
  Ties.objective (gameConstant A) (EncodeSites.replicate L.dim k (L.U h)) W
    (fun j => EncodeSites.replicate L.dim k (L.M h j)) L.positive

theorem score_eq (h : ℕ) {k : ℕ} (W : L.R.Mat P.Sites k) :
    L.score h (Flatten.reindexMatrix (Flatten.index L.index k) W) = L.objective h W :=
  Flatten.register_objective L.index L.R.ρ L.R.S L.color L.signs.w L.signs.values
    h P.linear L.matching.f Prod.fst k (gameConstant A) W

theorem score_eq_inverse (h : ℕ) {k : ℕ}
    (W : Matrix (Fin L.dim × Fin k) (Fin L.dim × Fin k) ℝ) :
    L.score h W = L.objective h (Flatten.reindexMatrix (Flatten.index L.index k).symm W) := by
  rw [← L.score_eq, Flatten.reindexMatrix_symm_right]

variable [NeZero A]

theorem score_attain (h : ℕ) (hyes : P.Perfect) :
    ∃ k : ℕ, 0 < k ∧ ∃ W : Matrix (Fin L.dim × Fin k) (Fin L.dim × Fin k) ℝ,
      Edge.IsProjection W ∧ L.score h W = 0 := by
  obtain ⟨k, hk, W, hW, hz⟩ := L.attain h hyes
  exact ⟨k, hk, _, (Flatten.isProjection_reindex (Flatten.index L.index k) W).mpr hW,
    (L.score_eq h W).trans hz⟩

theorem score_nonpos (h : ℕ) (hκ : 0 < κ)
    (hh : 2 * Fintype.card (GameColors A d) * (1 + 3 / Real.sqrt κ) ^ 2 ≤ (h : ℝ) ^ 2)
    {k : ℕ} (hk : 0 < k) (W : Matrix (Fin L.dim × Fin k) (Fin L.dim × Fin k) ℝ)
    (hW : Edge.IsProjection W) : L.score h W ≤ 0 := by
  rw [L.score_eq_inverse]
  exact L.nonpos h hκ hh hk _ ((Flatten.isProjection_reindex _ W).mpr hW)

theorem score_upper (h : ℕ) (hκ : 0 < κ)
    (hh : 2 * Fintype.card (GameColors A d) * (1 + 3 / Real.sqrt κ) ^ 2 ≤ (h : ℝ) ^ 2)
    {value : ℝ} (hv : 0 < value) (hno : P.Sound value) {k : ℕ} (hk : 0 < k)
    (W : Matrix (Fin L.dim × Fin k) (Fin L.dim × Fin k) ℝ)
    (hW : Edge.IsProjection W) : L.score h W ≤ -gameGap A κ value := by
  rw [L.score_eq_inverse]
  exact L.upper h hκ hh hv hno hk _ ((Flatten.isProjection_reindex _ W).mpr hW)

end GameLayout

/-- The nonlocal-game input after padding to a fixed number of answers
and listing the equally likely tests. Effectivity is handled separately. -/
structure FiniteGames (A : ℕ) (value : ℝ) where
  game : Code → FiniteGame A
  yes : ∀ c, (c.eval 0).Dom → (game c).Perfect
  no : ∀ c, ¬ (c.eval 0).Dom → (game c).Sound value

namespace FiniteGames

variable {A d s : ℕ} {κ value : ℝ} (F : FiniteGames A value)
variable (B : ∀ n : ℕ, 0 < n → Expansion d κ n)

def ports (c : Code) : PortData A d κ :=
  (F.game c).toPortData (fun x => B _ ((F.game c).height_pos x))

abbrev Layouts (s : ℕ) := ∀ c : Code, GameLayout s (F.ports B c)

variable [NeZero A]

/-- Every family of expanding actions admits all required finite choices.
This assertion makes no claim that an arbitrary choice is effective. -/
theorem layouts_exist (R : ∀ n : ℕ, 0 < n → Repetition s n κ) :
    ∃ L : F.Layouts B s, ∀ c, (L c).R = R _ (F.ports B c).sites_pos := by
  choose L hL using fun c => GameLayout.exists_layout_for (P := F.ports B c)
    (R _ (F.ports B c).sites_pos)
  exact ⟨L, hL⟩

variable (L : F.Layouts B s)

/-- One rational signed family for all machines. Its sole computability
field here is the dimension. The entry accessors are provided separately. -/
def singleInput (h : ℕ) (γ : ℚ) (hκ : 0 < κ) (hv : 0 < value)
    (hh : 2 * Fintype.card (GameColors A d) * (1 + 3 / Real.sqrt κ) ^ 2 ≤ (h : ℝ) ^ 2)
    (hγ : 0 < γ) (hγle : (γ : ℝ) ≤ gameGap A κ value)
    (hsize : Computable (fun c => (L c).dim)) : SingleInput (gameCount A d s) where
  m c := (L c).dim
  positive c := (L c).dim_pos
  mComputable := hsize
  a _ := gameConstant A
  U c := (L c).U h
  M c := (L c).M h
  signs c := (L c).positive
  γ := γ
  gap := hγ
  opBound := max 1 (2 * (h : ℝ))
  M_bound c j := RegisterCode.M_bound (L c).index (L c).R.ρ (L c).R.S (L c).signs.w
    h (L c).matching.f ((L c).color.symm j)
  U_diag c := RegisterCode.U_diag (L c).index h _ (F.ports B c).linear (L c).signs.w
  M_partial c j := RegisterCode.M_partial (L c).index (L c).R.ρ (L c).R.S (L c).signs.w
    h (L c).matching.f ((L c).color.symm j)
  M_nonneg c j := RegisterCode.M_nonneg (L c).index (L c).R.ρ (L c).R.S (L c).signs.w
    h (L c).matching.f ((L c).color.symm j)
  uValues := RegisterCode.uValues d h s
  mValues := RegisterCode.mValues h
  uEntries c x y := by
    change RegisterCode.field (L c).index h (L c).R.S.card (F.ports B c).linear
      (L c).signs.w x y ∈ _
    rw [(L c).R.card]
    exact RegisterCode.uEntries (L c).index h s _ (L c).signs.w d (F.ports B c).linear_range x y
  mEntries c j := RegisterCode.mEntries (L c).index (L c).R.ρ (L c).R.S (L c).signs.w
    h (L c).matching.f ((L c).color.symm j)
  yes c hc := (L c).score_attain h (F.yes c hc)
  no c hc k hk W hW := ((L c).score_upper h hκ hh hv (F.no c hc) hk W hW).trans (neg_le_neg hγle)

end FiniteGames
end Capacity
