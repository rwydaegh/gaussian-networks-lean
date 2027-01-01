import Capacity.Expanders
import Capacity.LayoutSpec
import Capacity.PlanePrime
import Capacity.PlaneStep

/-! Effective expansion and repetition families. The gap proof uses the same
certificate in both cases. The chart and prime selector fix uniform access to
the sizes and the twelve permutations. -/

noncomputable section
namespace Capacity
open SLGenerators Projective

namespace EffectivePlanes

private def expansionFamily (cert : NetzerThom) (n : ℕ) (hn : 0 < n) :
    Expansion 12 (1/3) n := by
  let p := prime n
  have hp := prime_spec n hn
  letI : Fact p.Prime := ⟨hp.1⟩
  let φ := (action p).comp (reduce p)
  refine ⟨size p, hp.2.2.1, hp.2.2.2, fun i => φ (enum i).val, ?_⟩
  intro k
  obtain ⟨q,r,hcert,hword,haug,hnorm⟩ := cert
  have ht := SOSPerm.transitive_closure_of_image S (reduce p) (closure_image_eq_top p)
    (action p) (action_trans p)
  have hg := SOSPerm.spectralGap_of_quadratic_certificate
    (X := Unit) (U := fun _ => Fin (size p)) S enum (fun _ => φ)
    (fun _ => ht) (Fin k) (1/3) (381/2000) (by norm_num) inv_mem_S
    (fun _ => SOSAlgebra.quadratic_certificate _ S inv_mem_S inv_ne_self
      Finset.univ q r hcert hword haug hnorm)
  exact hg ()

private def repetitionFamily (cert : NetzerThom) (n : ℕ) (hn : 0 < n) :
    Repetition 12 n (1/3) := by
  let p := prime (8*n)
  have hp := prime_spec (8*n) (by positivity)
  letI : Fact p.Prime := ⟨hp.1⟩
  letI : NeZero p := ⟨hp.1.ne_zero⟩
  classical
  refine { r := size p
           hr := hp.2.2.1
           G := SL p
           ρ := action p
           S := S.image (reduce p)
           card := (Finset.card_image_iff.mpr (reduce_injOn p hp.2.1)).trans card_S
           trans := action_trans p
           pair := fun _ _ _ _ => action_pair p
           gap := ?_ }
  intro I _ k P
  obtain ⟨q,r,hcert,hword,haug,hnorm⟩ := cert
  exact SOSTwirl.frobenius_gap_of_quadratic_certificate (action p)
    (reduce p) S (reduce_surjective p) (reduce_injOn p hp.2.1) inv_mem_S
    (SOSAlgebra.quadratic_certificate _ S inv_mem_S inv_ne_self
      Finset.univ q r hcert hword haug hnorm) P

private def gen (cert : NetzerThom) (n : ℕ) (hn : 0 < n) :
    Fin 12 ≃ (repetitionFamily cert n hn).S := by
  let p := prime (8*n)
  have hp := prime_spec (8*n) (by positivity)
  letI : Fact p.Prime := ⟨hp.1⟩
  letI : NeZero p := ⟨hp.1.ne_zero⟩
  classical
  change Fin 12 ≃ ↥(S.image (reduce p))
  refine Equiv.ofBijective (fun g => ⟨reduce p (enum g).val,
    Finset.mem_image_of_mem _ (enum g).property⟩) ⟨?_, ?_⟩
  · intro i j h
    exact enum.injective (Subtype.ext (reduce_injOn p hp.2.1
      (enum i).property (enum j).property (congrArg Subtype.val h)))
  · intro x
    obtain ⟨s, hs, he⟩ := Finset.mem_image.mp x.property
    obtain ⟨g, hg⟩ := enum.surjective ⟨s, hs⟩
    refine ⟨g, Subtype.ext ?_⟩
    change reduce p (enum g).val = x.val
    rw [hg]
    exact he

end EffectivePlanes

namespace NetzerThom
open EffectivePlanes

theorem effective_expansion (cert : NetzerThom) :
    ∃ B : ∀ n : ℕ, 0 < n → Expansion 12 (1/3) n, Nonempty (ExpansionAccess B) := by
  obtain ⟨step, hstep, hspec⟩ := step_exists
  refine ⟨expansionFamily cert, ⟨{
    copies := fun n => size (prime n)
    step := fun t => step (prime t.1, t.2)
    copies_comp := size_comp.comp prime_comp
    step_comp := hstep.comp ((prime_comp.comp Computable.fst).pair Computable.snd)
    copies_eq := fun _ _ => rfl
    step_eq := ?_ }⟩⟩
  intro n hn g u
  let : Fact (prime n).Prime := ⟨(prime_spec n hn).1⟩
  exact hspec (prime n) g u

theorem effective_repetition (cert : NetzerThom) :
    ∃ R : ∀ n : ℕ, 0 < n → Repetition 12 n (1/3), Nonempty (RepetitionAccess R) := by
  obtain ⟨step, hstep, hspec⟩ := step_exists
  have hp : Computable (fun n => prime (8*n)) :=
    prime_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 8) Computable.id)
  refine ⟨repetitionFamily cert, ⟨{
    size := fun n => size (prime (8*n))
    gen := gen cert
    step := fun t => step (prime (8*t.1), t.2)
    size_comp := size_comp.comp hp
    step_comp := hstep.comp ((hp.comp Computable.fst).pair Computable.snd)
    size_eq := fun _ _ => rfl
    step_eq := ?_ }⟩⟩
  intro n hn g u
  let : Fact (prime (8*n)).Prime := ⟨(prime_spec (8*n) (by positivity)).1⟩
  exact hspec (prime (8*n)) g u

end NetzerThom
end Capacity
