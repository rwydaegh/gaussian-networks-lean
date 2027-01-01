import Networks.Degree

/-!
Enumerate an arbitrary coded family of rational candidates, starting at
zero. An invalid code contributes zero. The same program handles every
value of the external parameter.
-/

namespace Networks.Enum

open Capacity Encodable Filter
open scoped Topology

private def qmax (x y : QCode) : QCode :=
  cond (decide (x.val < y.val)) y x

private theorem qmax_comp : Computable₂ qmax :=
  Computable.cond (QCode.lt_comp.comp Computable.fst Computable.snd) Computable.snd Computable.fst

private theorem qmax_val (x y : QCode) :
    ((qmax x y).val : ℝ) = max (x.val : ℝ) (y.val : ℝ) := by
  by_cases h : x.val < y.val
  · simp [qmax,h,max_eq_right (show (x.val : ℝ) ≤ y.val by exact_mod_cast h.le)]
  · simp [qmax,h,max_eq_left (show (y.val : ℝ) ≤ x.val by exact_mod_cast le_of_not_gt h)]

variable {γ α : Type*} [Primcodable α]

private def readCandidate (f : γ × α → QCode) (p : γ) (j : ℕ) : QCode :=
  ((decode (α := α) j).map (fun a => f (p,a))).getD (0,0,0)

private theorem readCandidate_comp [Primcodable γ] {f : γ × α → QCode}
    (hf : Computable f) : Computable₂ (readCandidate f) :=
  Computable₂.mk (((Computable.decode.comp Computable.snd).option_map
    (hf.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)).to₂).option_getD
    (Computable.const (0,0,0)))

/-- The j-th output is the maximum of zero and the candidates with codes below j. -/
def lowerStream (f : γ × α → QCode) (u : γ × ℕ) : QCode :=
  Nat.rec (motive := fun _ => QCode) (0,0,0)
    (fun j v => qmax v (readCandidate f u.1 j)) u.2

theorem lowerStream_comp [Primcodable γ] {f : γ × α → QCode}
    (hf : Computable f) : Computable (lowerStream f) := by
  unfold lowerStream
  exact Computable.nat_rec (h := fun (a : γ × ℕ) (b : ℕ × QCode) => qmax b.2 (readCandidate f a.1 b.1))
    Computable.snd (Computable.const (0,0,0))
    (qmax_comp.comp (Computable.snd.comp Computable.snd)
      ((readCandidate_comp hf).comp (Computable.fst.comp Computable.fst)
        (Computable.fst.comp Computable.snd))).to₂

theorem lowerStream_zero (f : γ × α → QCode) (p : γ) :
    ((lowerStream f (p,0)).val : ℝ) = 0 := by
  norm_num [lowerStream, QCode.val]

private theorem lowerStream_succ (f : γ × α → QCode) (p : γ) (j : ℕ) :
    ((lowerStream f (p,j+1)).val : ℝ) =
      max ((lowerStream f (p,j)).val : ℝ) ((readCandidate f p j).val : ℝ) :=
  qmax_val _ _

theorem lowerStream_mono (f : γ × α → QCode) (p : γ) :
    Monotone fun j => ((lowerStream f (p,j)).val : ℝ) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [lowerStream_succ]
  exact le_max_left _ _

theorem le_lowerStream (f : γ × α → QCode) (p : γ) (a : α) :
    ((f (p,a)).val : ℝ) ≤ (lowerStream f (p,encode a + 1)).val := by
  rw [lowerStream_succ]
  apply le_max_of_le_right
  simp [readCandidate]

theorem lowerStream_isLUB (f : γ × α → QCode) (p : γ) {C : ℝ}
    (hC : 0 ≤ C) (hupper : ∀ a, ((f (p,a)).val : ℝ) ≤ C)
    (hdense : ∀ y : ℝ, 0 ≤ y → y < C → ∃ a, y < ((f (p,a)).val : ℝ)) :
    IsLUB (Set.range fun j => ((lowerStream f (p,j)).val : ℝ)) C := by
  constructor
  · rintro _ ⟨j,rfl⟩
    change ((lowerStream f (p,j)).val : ℝ) ≤ C
    induction j with
    | zero => rw [lowerStream_zero]; exact hC
    | succ j ih =>
      rw [lowerStream_succ]
      refine max_le ih ?_
      unfold readCandidate
      cases decode (α := α) j with
      | none => simpa [QCode.val] using hC
      | some a => exact hupper a
  · intro y hy
    by_contra! h
    have hz : 0 ≤ y := (lowerStream_zero f p).symm.le.trans (hy (Set.mem_range_self 0))
    obtain ⟨a,ha⟩ := hdense y hz h
    exact ha.not_ge ((le_lowerStream f p a).trans (hy (Set.mem_range_self _)))

theorem lowerStream_tendsto (f : γ × α → QCode) (p : γ) {C : ℝ}
    (hC : 0 ≤ C) (hupper : ∀ a, ((f (p,a)).val : ℝ) ≤ C)
    (hdense : ∀ y : ℝ, 0 ≤ y → y < C → ∃ a, y < ((f (p,a)).val : ℝ)) :
    Tendsto (fun j => ((lowerStream f (p,j)).val : ℝ)) atTop (𝓝 C) :=
  tendsto_atTop_isLUB (lowerStream_mono f p) (lowerStream_isLUB f p hC hupper hdense)

/-- A computable rational family with supremum C after adjoining zero suffices. -/
theorem leftCE_of_candidates {f : α → QCode} {C : ℝ} (hf : Computable f)
    (hC : 0 ≤ C) (hupper : ∀ a, ((f a).val : ℝ) ≤ C)
    (hdense : ∀ y : ℝ, 0 ≤ y → y < C → ∃ a, y < ((f a).val : ℝ)) :
    LeftCE C := by
  let g (u : ℕ × α) := f u.2
  exact ⟨fun j => lowerStream g (0,j),
    (lowerStream_comp (f := g) (hf.comp Computable.snd)).comp
      ((Computable.const 0).pair Computable.id),
    lowerStream_mono g 0, lowerStream_isLUB g 0 hC hupper hdense⟩

end Networks.Enum
