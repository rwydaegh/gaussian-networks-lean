import Networks.NoUniform
import Networks.EnumSearchStream

/-!
The program inputs in the synthesis obstruction describe exactly the
nonnegative left-c.e. reals. Taking running maxima with zero removes
negative initial values and gives a stream starting at zero.
-/

namespace Networks.NoUniform

open Capacity Filter
open Nat.Partrec (Code)
open scoped Topology

theorem Prints.nonneg_leftCE {c : Code} {x : ℝ} (h : Prints c x) :
    0 ≤ x ∧ LeftCE x := by
  obtain ⟨q,hq,hpos,hm,ht⟩ := h
  have hc : Computable q := by
    apply Computable.encode_iff.mp
    refine (Code.eval_part.comp (Computable.const c) Computable.id).of_eq_tot ?_
    intro j
    change Encodable.encode (q j) ∈ c.eval j
    rw [hq j]
    exact Part.mem_some _
  exact ⟨ge_of_tendsto' ht (fun j => Rat.cast_nonneg.mpr (hpos j)),
    q,hc,hm,isLUB_of_tendsto_atTop hm ht⟩

theorem prints_of_nonneg_leftCE {x : ℝ} (hx : 0 ≤ x) (h : LeftCE x) :
    ∃ c : Code, Prints c x := by
  obtain ⟨q,hq,_,hs⟩ := h
  let f (u : ℕ × ℕ) := q u.2
  let r (j : ℕ) := Enum.lowerStream f (0,j)
  have hc : Computable r := (Enum.lowerStream_comp (f := f) (hq.comp Computable.snd)).comp
    ((Computable.const 0).pair Computable.id)
  obtain ⟨c,he⟩ := Code.exists_code.mp
    (Partrec.nat_iff.mp (Computable.encode_iff.mpr hc).partrec)
  have hm := Enum.lowerStream_mono f 0
  refine ⟨c,r,fun j => congrFun he j,fun j => Rat.cast_nonneg.mp
    ((Enum.lowerStream_zero f 0).symm.le.trans (hm (Nat.zero_le j))),hm,?_⟩
  refine Enum.lowerStream_tendsto f 0 hx (fun j => hs.1 (Set.mem_range_self j)) ?_
  intro y _ hy
  obtain ⟨_,⟨j,rfl⟩,hj⟩ := (lt_isLUB_iff hs).mp hy
  exact ⟨j,hj⟩

theorem prints_iff (x : ℝ) :
    (∃ c : Code, Prints c x) ↔ 0 ≤ x ∧ LeftCE x :=
  ⟨fun ⟨_,h⟩ => h.nonneg_leftCE, fun h => prints_of_nonneg_leftCE h.1 h.2⟩

end Networks.NoUniform

#print axioms Networks.NoUniform.prints_iff
