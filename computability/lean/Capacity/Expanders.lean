import Capacity.PlaneSize
import Capacity.SLGenerators
import Capacity.Projective
import Capacity.SOSAlgebra
import Capacity.SOSPerm
import Capacity.SOSTwirl
import Capacity.PortAssign
import Capacity.GameGeometry

/-! The two finite actions from a single rational group-algebra certificate.
The finite arithmetic that remains to be imported is stated in NetzerThom. -/
noncomputable section
namespace Capacity
open SLGenerators
open scoped MonoidAlgebra

def NetzerThom : Prop :=
  ∃ (q : Fin 112 → ℚ[SLZ]) (r : ℚ[SLZ]),
    SOSAlgebra.Certificate S (561 / 2000) Finset.univ q r ∧
    (∀ g ∈ r.coeff.support, ∃ w : List SLZ, w.prod = g ∧ w.length ≤ 4 ∧ ∀ s ∈ w, s ∈ S) ∧
    (∑ g ∈ r.coeff.support, r.coeff g = 0) ∧
    (∑ g ∈ r.coeff.support, |r.coeff g| ≤ (9 / 400 : ℚ))

namespace NetzerThom

theorem expansion (cert : NetzerThom) (h : ℕ) (hh : 0 < h) :
    Nonempty (Expansion 12 (1/3) h) := by
  obtain ⟨p,hp,h3,hl,hu⟩ := plane_size h hh
  let : Fact p.Prime := ⟨hp⟩
  let e : Fin 12 ≃ ↥S := (Fintype.equivFinOfCardEq
    ((Fintype.card_coe S).trans card_S)).symm
  let φ := (Projective.perm p).comp (reduce p)
  refine ⟨⟨Projective.size p, hl, hu, fun i => φ (e i).val, ?_⟩⟩
  intro k
  obtain ⟨q,r,hcert,hword,haug,hnorm⟩ := cert
  have ht := SOSPerm.transitive_closure_of_image S (reduce p) (closure_image_eq_top p)
    (Projective.perm p) (Projective.exists_perm_apply_eq p)
  have hg := SOSPerm.spectralGap_of_quadratic_certificate
    (X := Unit) (U := fun _ => Fin (Projective.size p)) S e (fun _ => φ)
    (fun _ => ht) (Fin k) (1/3) (381/2000) (by norm_num) inv_mem_S
    (fun _ => SOSAlgebra.quadratic_certificate _ S inv_mem_S inv_ne_self
      Finset.univ q r hcert hword haug hnorm)
  exact hg ()

theorem repetition (cert : NetzerThom) (n : ℕ) (hn : 0 < n) :
    Nonempty (Repetition 12 n (1/3)) := by
  obtain ⟨p,hp,h3,hl,_⟩ := plane_size (8*n) (by positivity)
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  classical
  refine ⟨{ r := Projective.size p
            hr := hl
            G := Projective.SL p
            ρ := Projective.perm p
            S := S.image (reduce p)
            card := (Finset.card_image_iff.mpr (reduce_injOn p h3)).trans card_S
            trans := Projective.exists_perm_apply_eq p
            pair := fun _ _ _ _ => Projective.exists_perm_apply_eq_pair p
            gap := ?_ }⟩
  intro I _ k P
  obtain ⟨q,r,hcert,hword,haug,hnorm⟩ := cert
  exact SOSTwirl.frobenius_gap_of_quadratic_certificate (Projective.perm p)
    (reduce p) S (reduce_surjective p) (reduce_injOn p h3) inv_mem_S
    (SOSAlgebra.quadratic_certificate _ S inv_mem_S inv_ne_self
      Finset.univ q r hcert hword haug hnorm) P

end NetzerThom
end Capacity
