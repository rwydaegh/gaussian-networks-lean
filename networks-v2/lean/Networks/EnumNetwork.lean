import Networks.EnumOperational
import Networks.GapAugEncodeCodec

/-!
The approximation and synthesis theorems use tables with one topological
level per relay. This computable change of representation includes the
direct gain and implements exactly the same level check as the decoder.
-/
noncomputable section

namespace Networks.Enum

open Capacity GapAugEncode Filter
open scoped Topology Computability

/-- Use coordinate zero for the source column and sink row. -/
def networkEntry (d : Network) (i j : ℕ) : QCode :=
  if i = 0 then
    if j = 0 then d.2.1 else (rowAt d (j - 1)).2.2.1
  else if j = 0 then (rowAt d (i - 1)).2.1
  else gainAt d (i - 1) (j - 1)

theorem networkEntry_comp :
    Computable (fun t : Network × ℕ × ℕ => networkEntry t.1 t.2.1 t.2.2) := by
  have hd : Computable (Prod.fst : Network × ℕ × ℕ → Network) := Computable.fst
  have hi : Computable (fun t : Network × ℕ × ℕ => t.2.1) := Computable.fst.comp Computable.snd
  have hj : Computable (fun t : Network × ℕ × ℕ => t.2.2) := Computable.snd.comp Computable.snd
  have hi' := Primrec.nat_sub.to_comp.comp hi (Computable.const 1)
  have hj' := Primrec.nat_sub.to_comp.comp hj (Computable.const 1)
  have hi0 := Primrec.eq.decide.to_comp.comp hi (Computable.const 0)
  have hj0 := Primrec.eq.decide.to_comp.comp hj (Computable.const 0)
  have hdirect := Computable.fst.comp (Computable.snd.comp hd)
  have hsource := Computable.fst.comp (Computable.snd.comp (rowAt_computable.comp hd hi'))
  have hsink := Computable.fst.comp (Computable.snd.comp
    (Computable.snd.comp (rowAt_computable.comp hd hj')))
  have hgain := gainAt_computable.comp (hd.pair (hi'.pair hj'))
  exact (hi0.cond (hj0.cond hdirect hsink) (hj0.cond hsource hgain)).of_eq
    (fun t => by simp [networkEntry, Bool.cond_eq_ite])

private def makeMatrix {A : Type} (size : A → ℕ) (val : A → ℕ → ℕ → QCode)
    (d : A) : Table.Net :=
  (size d, 0, List.ofFn fun i : Fin (size d) =>
    List.ofFn fun j : Fin (size d) => val d i j)

private theorem makeMatrix_comp {A : Type} [Primcodable A] {size : A → ℕ}
    {val : A → ℕ → ℕ → QCode} (hs : Computable size)
    (hv : Computable (fun t : A × ℕ × ℕ => val t.1 t.2.1 t.2.2)) :
    Computable (makeMatrix size val) := by
  let z (_ : A) (_ : ℕ) := natCode 0
  have hz : Computable₂ z := Computable₂.mk (Computable.const _)
  have hc : Computable (build size (fun _ _ => 0) z z val) :=
    build_computable hs (Computable₂.mk (Computable.const 0)) hz hz hv
  have hrows : Primrec (fun t : Network => t.2.2.map (fun v => v.2.2.2)) :=
    Primrec.list_map (Primrec.snd.comp Primrec.snd)
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).to₂
  apply (hs.pair ((Computable.const 0).pair (hrows.to_comp.comp hc))).of_eq
  intro d
  simp only [List.map_ofFn, Function.comp_def, makeMatrix]

def networkMatrix : Network → Table.Net :=
  makeMatrix (fun d => d.1 + 1) networkEntry

theorem networkMatrix_comp : Computable networkMatrix :=
  makeMatrix_comp (size := fun d : Network => d.1 + 1) (val := networkEntry)
    (Computable.succ.comp Computable.fst) networkEntry_comp

private theorem getD_ofFn {α : Type} {k : ℕ} (f : Fin k → α) (j : Fin k) (v : α) :
    (List.ofFn f).getD j.val v = f j := by
  simp [List.getD_eq_getElem?_getD, j.isLt]

theorem networkMatrix_coeff (d : Network) (i j : Fin (d.1 + 1)) :
    Table.coeff (networkMatrix d) i j = networkEntry d i j := by
  simp only [networkMatrix, makeMatrix, Table.coeff, getD_ofFn]

theorem represents_decodeOn {ι : Type} [Fintype ι] (d : Network) (e : ι ≃ Fin d.1) :
    Represents (networkMatrix d) ((decodeOn d e).withDirect d.2.1.val) := by
  let l := (Equiv.optionCongr e).trans (finSuccEquiv d.1).symm
  refine ⟨l,rfl,?_⟩
  intro i j
  change (Table.coeff (networkMatrix d) (l i).val (l j).val).val =
    Table.gain ((decodeOn d e).withDirect d.2.1.val) i j
  rw [networkMatrix_coeff d (l i) (l j)]
  cases i with
  | none => cases j <;> simp [l, networkEntry, Table.gain, RelayChannel.withDirect, decodeOn]
  | some i =>
    cases j with
    | none => simp [l, networkEntry, Table.gain, RelayChannel.withDirect, decodeOn]
    | some j =>
      simp [l, networkEntry, Table.gain, RelayChannel.withDirect, decodeOn, gainAt]
      split <;> simp

theorem represents_decode (d : Network) :
    Represents (networkMatrix d) ((decode d).withDirect d.2.1.val) :=
  represents_decodeOn d (Equiv.refl _)

/-- The two operational capacities are invariant under relay relabeling.
Both are the unique limit of a common rational sequence. -/
theorem capacity_decodeOn {ι : Type} [Fintype ι] (d : Network) (e : ι ≃ Fin d.1) :
    ((decodeOn d e).withDirect d.2.1.val).capacity =
      ((decode d).withDirect d.2.1.val).capacity := by
  have h := (bitBounds_spec (represents_decodeOn d e)).2.unique
    (bitBounds_spec (represents_decode d)).2
  exact (div_left_inj₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne').mp h

theorem averageCapacity_decodeOn {ι : Type} [Fintype ι] (d : Network) (e : ι ≃ Fin d.1) :
    ((decodeOn d e).withDirect d.2.1.val).averageCapacity =
      ((decode d).withDirect d.2.1.val).averageCapacity := by
  simp only [FullRelayChannel.averageCapacity_eq_capacity, capacity_decodeOn d e]

def networkBits (u : Network × ℕ) : QCode :=
  bitBounds (networkMatrix u.1, u.2)

theorem networkBits_comp : Computable networkBits :=
  bitBounds_comp.comp ((networkMatrix_comp.comp Computable.fst).pair Computable.snd)

theorem networkBits_spec (d : Network) :
    StreamAt networkBits d (((decode d).withDirect d.2.1.val).capacity / Real.log 2) := by
  change StreamAt bitBounds (networkMatrix d) _
  exact bitBounds_spec (represents_decode d)

theorem network_lower_cut :
    REPred (fun u : Network × QCode =>
      (u.2.val : ℝ) < ((decode u.1).withDirect u.1.2.1.val).capacity / Real.log 2) :=
  (belowStream_re networkBits_comp).of_eq fun _ => (networkBits_spec _).belowStream_iff _

/-- One pair of algorithms for every serialized network, even when some
rows are short. Missing entries and edges violating the level test evaluate
to zero just as in the main decoder. -/
theorem network_enumeration :
    ∃ bits nats : Network × ℕ → QCode, Computable bits ∧ Computable nats ∧
      ∀ d : Network, let H := (decode d).withDirect d.2.1.val
        StreamAt bits d (H.capacity / Real.log 2) ∧ StreamAt nats d H.capacity ∧
        StreamAt bits d (H.averageCapacity / Real.log 2) ∧ StreamAt nats d H.averageCapacity := by
  obtain ⟨g,hg,hg'⟩ := uniform_nats_of_bits networkBits_comp
  refine ⟨networkBits,g,networkBits_comp,hg,?_⟩
  intro d
  dsimp only
  rw [FullRelayChannel.averageCapacity_eq_capacity]
  have hb := networkBits_spec d
  have hn := hg' d _ (FullRelayChannel.capacity_nonneg _) hb
  exact ⟨hb,hn,hb,hn⟩

end Networks.Enum

#print axioms Networks.Enum.network_enumeration
#print axioms Networks.Enum.network_lower_cut
#print axioms Networks.Enum.capacity_decodeOn
