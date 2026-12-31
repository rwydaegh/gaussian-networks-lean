import Advance.ClassReduction
import Advance.CanonNarrow

/-! The canonical samplers for Xu's gap, indexed by partial recursive code. -/

namespace Capacity.LIN

open LinearTest
open Nat.Partrec (Code)

private theorem serialize_effective {F : List Bool → Canon.Sampler} (he : Canon.Effective F) :
    Canon.Effective (F ∘ Reduction.serialize) := by
  have with_tape :=
    (Reduction.serialize_pr.comp (Primrec.fst (β := ℕ))).pair Primrec.snd
  have with_column :=
    (Reduction.serialize_pr.comp (Primrec.fst (β := ℕ × ℕ))).pair Primrec.snd
  exact ⟨he.tape.comp Reduction.serialize_pr, he.name.comp with_tape,
    he.label.comp with_column, he.single.comp with_tape, he.rhs.comp with_tape⟩

private theorem from_narrow (G : ℕ → Game.LCS) {s : ℝ}
    (hG : Language.Narrow (G ∘ Reduction.payload)) (hs : Language.OnStrings G s) :
    ∃ F : Code → Canon.Sampler, Canon.Effective F ∧
      (∀ c : Code, (c.eval 0).Dom → Game.attained (F c).game) ∧
      (∀ c : Code, ¬ (c.eval 0).Dom → Game.value (F c).game ≤ s) := by
  obtain ⟨S⟩ := hG.2
  refine ⟨S.rows ∘ Reduction.serialize, serialize_effective S.effective, ?_, ?_⟩
  · intro c hc
    obtain ⟨m⟩ := S.correct (Reduction.serialize c)
    exact m.sameDraw.attained.mpr ((hs.2 c).1.mp hc)
  · intro c hc
    obtain ⟨m⟩ := S.correct (Reduction.serialize c)
    exact m.sameDraw.value.trans_le ((hs.2 c).2.2 hc)

theorem effective_sampler :
    ∃ (s : ℝ) (F : Code → Canon.Sampler), 0 < s ∧ s < 1 ∧ Canon.Effective F ∧
      (∀ c : Code, (c.eval 0).Dom → Game.attained (F c).game) ∧
      (∀ c : Code, ¬ (c.eval 0).Dom → Game.value (F c).game ≤ s) := by
  obtain ⟨s, hs₀, hs₁, p, hp, R, C, Z, h⟩ := Recovery.parity_reduction
  let _ : Fact p.Prime := hp
  obtain ⟨F, he, hy, hn⟩ :=
    from_narrow _ (Recovery.narrow_family _ p R C Z h.arity) (Language.strings h hs₁)
  exact ⟨s, F, hs₀, hs₁, he, hy, hn⟩

end Capacity.LIN
