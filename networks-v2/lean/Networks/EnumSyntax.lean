import Networks.EnumSyntaxBy
import Networks.EnumSyntaxRules

/-!
The uniform primitive recursive test on rational gain and path tables agrees
with the code-independent success certificate, for any labeling of the nodes.
-/

noncomputable section
namespace Networks.Enum.Table

open Capacity

variable {ι : Type} [Fintype ι] (H : FullRelayChannel ι) (d : Net)
    (e : Option ι ≃ Fin d.1) (h0 : d.2.1 = (e none).val)
    (hg : ∀ i j, (coeff d (e i).val (e j).val).val = gain H i j)
    (r : Table)

include hg in
theorem rawMean_eq (a : Fin r.N) (i : Option ι) (t : Fin r.n) :
    rawMean d r a.val (e i).val t.val = mean H (pathsBy d e r a) i t := by
  unfold rawMean
  rw [← Equiv.sum_comp e (fun j => (coeff d (e i).val j.val).val *
    (r.sent a.val j.val t.val).val), Fintype.sum_option]
  cases i <;> simp only [hg, gain, mean, pathsBy]

include hg in
theorem rawSep_iff (a b : Fin r.N) (i : Option ι) (t : Fin r.n) :
    rawSep d r a.val b.val (e i).val t.val ↔
      Sep H (pathsBy d e r a) (pathsBy d e r b) i t := by
  unfold rawSep Sep
  rw [rawMean_eq H d e hg r a, rawMean_eq H d e hg r b]
  rfl

include h0 hg in
theorem test_iff :
    test d r = true ↔ Valid H r.m (pathsBy d e r) := by
  rw [test_iff_rules]
  unfold Rules allFin exFin
  rw [h0]
  constructor
  · rintro ⟨hm, hmsg, hen, hs, hd, hr, ht⟩
    refine ⟨hm, hmsg, fun a i => hen a (e i), hs, ?_, ?_, ?_⟩
    · intro a b hab he
      obtain ⟨j,t,h⟩ := hd a b (fun h => hab (Fin.ext h)) he
      obtain ⟨i,rfl⟩ := e.surjective j
      exact ⟨i,t,h⟩
    · intro a b i t hne
      have hindex : (e (some i)).val ≠ (e none).val :=
        fun he => Option.some_ne_none i (e.injective (Fin.ext he))
      obtain ⟨s,hs',hsep⟩ := hr a b (e (some i)) hindex t hne
      exact ⟨s,hs',(rawSep_iff H d e hg r a b (some i) s).mp hsep⟩
    · intro a b hab
      obtain ⟨t,hsep⟩ := ht a b hab
      exact ⟨t,(rawSep_iff H d e hg r a b none t).mp hsep⟩
  · intro h
    refine ⟨h.pos,h.msg,?_,h.source,?_,?_,?_⟩
    · intro a j
      obtain ⟨i,rfl⟩ := e.surjective j
      exact h.energy a i
    · intro a b hab he
      obtain ⟨i,t,hsep⟩ := h.disjoint a b (fun h' => hab (congrArg Fin.val h')) he
      exact ⟨e i,t,hsep⟩
    · intro a b j hj t hne
      obtain ⟨i,rfl⟩ := e.surjective j
      cases i with
      | none => exact (hj rfl).elim
      | some i =>
        obtain ⟨s,hs,hsep⟩ := h.relay a b i t hne
        exact ⟨s,hs,(rawSep_iff H d e hg r a b (some i) s).mpr hsep⟩
    · intro a b hab
      obtain ⟨t,hsep⟩ := h.sink a b hab
      exact ⟨t,(rawSep_iff H d e hg r a b none t).mpr hsep⟩

def check (H : FullRelayChannel ι) (r : Table) : Bool := test (network H) r

theorem check_prim : Primrec (check H) :=
  test_prim.comp (Primrec.const (network H)) Primrec.id

theorem check_comp : Computable (check H) := (check_prim H).to_comp

theorem check_iff : check H r = true ↔ Valid H r.m (paths ι r) :=
  test_iff H (network H) (nodeEquiv ι) rfl (network_coeff H) r

end Networks.Enum.Table
