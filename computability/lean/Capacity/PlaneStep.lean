import Capacity.PlaneChart
import Capacity.PlaneCompute
import Capacity.PlaneMove
import Capacity.PlaneFind

/-! The permutation action in the explicit chart. A bounded search for a point
and a scalar gives a uniform algorithm for all prime fields and all twelve steps. -/

noncomputable section
namespace Capacity.EffectivePlanes
open Capacity.Projective Capacity.SLGenerators

variable (p : ℕ) [Fact p.Prime]

def action : SL p →* Equiv.Perm (Fin (size p)) :=
  (chart p).symm.permCongrHom.toMonoidHom.comp (MulAction.toPermHom (SL p) (Point p))

theorem chart_action (g : SL p) (u : Fin (size p)) :
    chart p (action p g u) = g • chart p u :=
  (chart p).apply_symm_apply _

theorem action_trans (a b : Fin (size p)) : ∃ g : SL p, action p g a = b := by
  let : MulAction.IsPretransitive (SL p) (Point p) :=
    MulAction.isPretransitive_of_is_two_pretransitive
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (SL p) (chart p a) (chart p b)
  exact ⟨g, (chart p).injective ((chart_action p g a).trans hg)⟩

theorem action_pair {a b c d : Fin (size p)} (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ g : SL p, action p g a = c ∧ action p g b = d := by
  obtain ⟨g, hg, hg'⟩ :=
    (MulAction.is_two_pretransitive_iff (G := SL p) (α := Point p)).mp inferInstance
      ((chart p).injective.ne hab) ((chart p).injective.ne hcd)
  exact ⟨g, (chart p).injective ((chart_action p g a).trans hg),
    (chart p).injective ((chart_action p g b).trans hg')⟩

theorem size_comp : Computable size := by
  change Computable (fun p : ℕ => p^2 + p + 1)
  simp only [pow_two]
  exact Computable.succ.comp (Primrec.nat_add.to_comp.comp
    (Primrec.nat_mul.to_comp.comp Computable.id Computable.id) Computable.id)

private abbrev Input := ℕ × ℕ × ℕ
private abbrev Trial := Input × ℕ × ℕ

/-- A trial proposes an output point and a field scalar. -/
private def valid (t : Trial) : Prop :=
  ∀ k : Fin 3, (t.2.2 * coord t.1.1 t.2.1 k.val) % t.1.1 =
    move t.1.1 t.1.2.1 t.1.2.2 k.val % t.1.1

private theorem three_tests {α : Type} [Primcodable α] (f h : α → ℕ → ℕ)
    (hf : ∀ k, Computable (fun t => f t k)) (hh : ∀ k, Computable (fun t => h t k)) :
    ComputablePred (fun t => ∀ k : Fin 3, f t k.val = h t k.val) := by
  have test (k : ℕ) : Computable (fun t => decide (f t k = h t k)) :=
    Primrec.eq.decide.to_comp.comp (hf k) (hh k)
  refine ComputablePred.computable_iff.mpr ⟨_, Primrec.and.to_comp.comp (test 0)
    (Primrec.and.to_comp.comp (test 1) (test 2)), ?_⟩
  funext t
  simp [Fin.forall_fin_succ]

private theorem comp₃ {α : Type} [Primcodable α] (f : ℕ → ℕ → ℕ → ℕ)
    (hf : Computable (fun t : ℕ × ℕ × ℕ => f t.1 t.2.1 t.2.2))
    {x y z : α → ℕ} (hx : Computable x) (hy : Computable y) (hz : Computable z) :
    Computable (fun t => f (x t) (y t) (z t)) :=
  hf.comp (hx.pair (hy.pair hz))

private theorem comp₄ {α : Type} [Primcodable α] (f : ℕ → ℕ → ℕ → ℕ → ℕ)
    (hf : Computable (fun t : ℕ × ℕ × ℕ × ℕ => f t.1 t.2.1 t.2.2.1 t.2.2.2))
    {w x y z : α → ℕ} (hw : Computable w) (hx : Computable x) (hy : Computable y)
    (hz : Computable z) : Computable (fun t => f (w t) (x t) (y t) (z t)) :=
  hf.comp (hw.pair (hx.pair (hy.pair hz)))

private theorem valid_comp : ComputablePred valid := by
  have hp : Computable (fun t : Trial => t.1.1) := Computable.fst.comp Computable.fst
  have hg : Computable (fun t : Trial => t.1.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.fst)
  have hu : Computable (fun t : Trial => t.1.2.2) :=
    Computable.snd.comp (Computable.snd.comp Computable.fst)
  have hv : Computable (fun t : Trial => t.2.1) := Computable.fst.comp Computable.snd
  have hc : Computable (fun t : Trial => t.2.2) := Computable.snd.comp Computable.snd
  refine three_tests (fun t : Trial => fun k => (t.2.2 * coord t.1.1 t.2.1 k) % t.1.1)
    (fun t : Trial => fun k => move t.1.1 t.1.2.1 t.1.2.2 k % t.1.1) ?_ ?_
  · intro k
    have hcoord := comp₃ coord coord_comp hp hv (Computable.const k)
    have hprod := Primrec.nat_mul.to_comp.comp hc hcoord
    exact Primrec.nat_mod.to_comp.comp hprod hp
  · intro k
    have hmove := comp₄ move move_comp hp hg hu (Computable.const k)
    exact Primrec.nat_mod.to_comp.comp hmove hp

private theorem valid_iff (g : Fin 12) (u v c : ℕ) :
    valid ((p, g.val, u), v, c) ↔ (c : ZMod p) • vec p v = movedVec p g.val u := by
  rw [funext_iff]
  simp only [valid, vec, movedVec, Pi.smul_apply, smul_eq_mul, ← Nat.cast_mul,
    ZMod.natCast_eq_natCast_iff']

private theorem destination_iff (g : Fin 12) (u v : Fin (size p)) :
    action p (reduce p (enum g).val) u = v ↔
      ∃ c < size p, valid ((p, g.val, u.val), v.val, c) := by
  rw [← (chart p).injective.eq_iff, chart_action, chart_apply, chart_apply, move_eq,
    point, Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c.val, c.val_lt.trans_le (by unfold size; omega), ?_⟩
    rw [valid_iff, ZMod.natCast_zmod_val]
    exact hc
  · rintro ⟨c, _, hc⟩
    exact ⟨c, (valid_iff p g _ _ _).mp hc⟩

/-- The arithmetic algorithm is total even outside the prime and index ranges. -/
theorem step_exists :
    ∃ step : ℕ × ℕ × ℕ → ℕ, Computable step ∧
      ∀ p : ℕ, ∀ [Fact p.Prime], ∀ (g : Fin 12) (u : Fin (size p)),
        step (p, g.val, u.val) = (action p (reduce p (enum g).val) u).val := by
  obtain ⟨step, hstep, hspec⟩ := find_two (fun x : Input => size x.1) valid
    (size_comp.comp Computable.fst) valid_comp
  refine ⟨step, hstep, ?_⟩
  intro p hp g u
  let v := action p (reduce p (enum g).val) u
  obtain ⟨hlt, hvalid⟩ := hspec (p, g.val, u.val)
    ⟨v.val, v.isLt, (destination_iff p g u v).mp rfl⟩
  exact congrArg Fin.val ((destination_iff p g u ⟨_, hlt⟩).mpr hvalid).symm

end Capacity.EffectivePlanes
