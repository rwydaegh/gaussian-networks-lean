import Networks.ICSumTableLawRaw
import Networks.ICSumTableLaw
import Mathlib.Data.List.OfFn

/-! Every rational table can be stored in the total finite syntax. Only
the names of messages change, so the operational probabilities are preserved. -/

noncomputable section

namespace Networks.ICSum

open Letters Letters.Channel Letters.Operational Capacity MeasureTheory

private theorem read_ofFn {α : Type} [Inhabited α] {m : ℕ} (f : Fin m → α) (j : Fin m) :
    (List.ofFn f).getI j.val = f j := by
  rw [List.getI_eq_getElem _ (by simp), List.getElem_ofFn]

private def traces (k : ℕ) : List (List Bool) :=
  (Finset.univ : Finset (Fin k → Bool)).toList.map List.ofFn

private theorem mem_traces {k : ℕ} (bits : List Bool) (h : bits.length = k) :
    bits ∈ traces k := by
  subst k
  exact List.mem_map.mpr ⟨bits.get, Finset.mem_toList.mpr (Finset.mem_univ _),
    List.ofFn_get _⟩

private theorem lookup_bits (f : List Bool → ℕ) (l : List (List Bool))
    (bits : List Bool) (h : bits ∈ l) :
    ((l.map (fun p => (p, f p))).foldr
      (fun p acc => if p.1 = bits then p.2 else acc) 0) = f bits := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.map_cons, List.foldr_cons]
    by_cases ha : a = bits
    · simp [ha]
    · exact (ite_eq_right ha).trans (ih ((List.mem_cons.mp h).resolve_left (Ne.symm ha)))

private theorem remap_tests {n : ℕ} (q : ℚ → QCode) (hq : ∀ a, (q a).val = a)
    (l : List (Fin (n+1) × ℚ)) :
    (l.map (fun p => (p.1.val, q p.2))).map
      (fun p => (Fin.ofNat (n+1) p.1, p.2.val)) = l := by
  simp [List.map_map, Function.comp_def, hq]

/-- Row and column indices in the stored lists are the finite message and
time indices. The answer list only needs traces of the prescribed length. -/
theorem encode_user {n : ℕ} (u : User (n+1)) (h : IsTable u) :
    ∃ c : Raw, ∃ e : u.M ≃ (c.user n).M,
      (∀ m, (c.user n).X (e m) = u.X m) ∧ (∀ x, (c.user n).decode x = e (u.decode x)) := by
  classical
  obtain ⟨hX, l, f, hf⟩ := h
  choose X hX using hX
  choose q hq using QCode.surjective_val
  let k := Fintype.card u.M - 1
  let e : u.M ≃ Fin (k+1) := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin]; exact (Nat.sub_add_cancel (Fintype.card_pos (α := u.M))).symm)
  let row := fun j : Fin (k+1) => List.ofFn fun t => q (X (e.symm j) t)
  let answer := fun b : List Bool => (e (f b)).val
  let c : Raw := (k, List.ofFn row, l.map (fun p => (p.1.val, q p.2)),
    (traces l.length).map (fun b => (b, answer b)))
  refine ⟨c, e, ?_, ?_⟩
  · intro m
    ext t
    change ((((List.ofFn row).getI (e m).val).getI t.val).val : ℝ) = u.X m t
    rw [read_ofFn row, hX]
    unfold row
    rw [read_ofFn, hq, e.symm_apply_apply]
  · intro x
    have hh : c.tests n = l := remap_tests q hq l
    have hb : record l x ∈ traces l.length := mem_traces _ (by simp [record])
    apply Fin.ext
    rw [Raw.decode_val, hh, hf]
    change c.read (record l x) = answer (record l x)
    change (((traces l.length).map (fun b => (b, answer b))).foldr
      (fun p acc => if p.1 = record l x then p.2 else acc) 0) % (k+1) = _
    rw [lookup_bits answer _ _ hb, Nat.mod_eq_of_lt (e (f (record l x))).isLt]

/-- Encode all users at the same block length. In particular, the expected
power test remains strict after encoding whenever it was strict before. -/
theorem encode_users {ι : Type} [Fintype ι] {n : ℕ} (H : ScalarIC ι)
    (u : ι → User (n+1)) (h : ∀ i, IsTable (u i)) :
    ∃ c : ι → Raw, (∀ i, (c i).1 + 1 = Fintype.card (u i).M) ∧
      H.jointError (fun i => (c i).user n) = H.jointError u ∧
      ∀ i, (∫ m, ‖((c i).user n).X m‖^2 ∂Fano.uniform ((c i).user n).M) =
        (∫ m, ‖(u i).X m‖^2 ∂Fano.uniform (u i).M) := by
  choose c e hx hd using fun i => encode_user (u i) (h i)
  let v : ι → User (n+1) := fun i => (c i).user n
  exact ⟨c, fun i => ((c i).card n).symm.trans (Fintype.card_congr (e i)).symm,
    jointError_relabel H u v e hx hd, energy_relabel u v e hx⟩

end Networks.ICSum
