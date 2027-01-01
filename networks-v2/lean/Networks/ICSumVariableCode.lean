import Networks.ICSumUniformBase
import Networks.ICSumEffectiveCode
import Networks.ICSumTableLawEncode

/-! A common finite syntax for codes of all scalar interference channels.
The input determines how many rows to read, including the empty family. -/

noncomputable section
namespace Networks.ICSum.Variable

open Letters Letters.Operational MeasureTheory

abbrev Book := ℕ × List Raw

def row (c : Book) (i : ℕ) : Raw := c.2.getI i

def users (p : Input) (c : Book) (i : Fin p.1) : User (c.1+1) :=
  (row c i.val).user c.1

theorem row_comp : Computable₂ row :=
  (Primrec.list_getI.to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd).to₂

theorem sizes_comp : Computable₂ (fun c : Book => fun i : ℕ => (row c i).1+1) :=
  (Computable.succ.comp (Computable.fst.comp row_comp)).to₂

private def count (c : Book) (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 1 (fun i r => r * ((row c i).1+1)) n

private theorem count_comp : Computable₂ count :=
  Computable₂.mk (Computable.nat_rec (h := fun a : Book × ℕ => fun p : ℕ × ℕ =>
    p.2 * ((row a.1 p.1).1+1)) Computable.snd (Computable.const 1)
      (Primrec.nat_mul.to_comp.comp (Computable.snd.comp Computable.snd)
        (sizes_comp.comp (Computable.fst.comp Computable.fst)
          (Computable.fst.comp Computable.snd))).to₂)

private theorem count_eq (c : Book) (n : ℕ) :
    count c n = ∏ i : Fin n, ((row c i.val).1+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change count c n * ((row c n).1+1) = _
    rw [ih, Fin.prod_univ_castSucc]
    rfl

theorem card_comp : Computable (fun z : Input × Book => ∏ i, Fintype.card (users z.1 z.2 i).M) := by
  refine (count_comp.comp Computable.snd (Computable.fst.comp Computable.fst)).of_eq fun z => ?_
  rw [count_eq]
  exact Finset.prod_congr rfl fun i _ => (Raw.card (row z.2 i.val) z.2.1).symm

private def test (c : Book) (n : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i b => b && (row c i).energyTest c.1) n

private theorem test_comp : Computable₂ test :=
  Computable₂.mk (Computable.nat_rec (h := fun a : Book × ℕ => fun p : ℕ × Bool =>
    p.2 && (row a.1 p.1).energyTest a.1.1) Computable.snd (Computable.const true)
      (Primrec.and.to_comp.comp (Computable.snd.comp Computable.snd)
        (Raw.energyTest_comp.comp (row_comp.comp (Computable.fst.comp Computable.fst)
          (Computable.fst.comp Computable.snd))
            (Computable.fst.comp (Computable.fst.comp Computable.fst)))).to₂)

private theorem test_iff (c : Book) (n : ℕ) :
    test c n = true ↔ ∀ i : Fin n, (row c i.val).energyTest c.1 = true := by
  induction n with
  | zero => simp [test]
  | succ n ih =>
    change (test c n && (row c n).energyTest c.1) = true ↔ _
    rw [Bool.and_eq_true, ih, Fin.forall_fin_succ']
    rfl

def energy (p : Input) (c : Book) : Bool := test c p.1

theorem energy_comp : Computable (fun z : Input × Book => energy z.1 z.2) :=
  test_comp.comp Computable.snd (Computable.fst.comp Computable.fst)

theorem energy_iff (p : Input) (c : Book) :
    energy p c = true ↔ ∀ i, (∫ m, ‖(users p c i).X m‖ ^ 2 ∂Fano.uniform (users p c i).M) <
      (c.1 + 1 : ℕ) := by
  simp only [energy, test_iff, Raw.energyTest_iff, users]
  rfl

/-- Every finite table is represented exactly up to relabeling of each
message alphabet. Encoding preserves the error and each expected energy. -/
theorem represent (p : Input) (d : ℕ) (u : Fin p.1 → User (d+1)) (h : ∀ i, IsTable (u i)) :
    ∃ a : Book, a.1 = d ∧
      (∏ i, Fintype.card (users p a i).M) = (∏ i, Fintype.card (u i).M) ∧
      (channel p).jointError (users p a) = (channel p).jointError u ∧
      (∀ i, (∫ m, ‖(users p a i).X m‖ ^ 2 ∂Fano.uniform (users p a i).M) =
        (∫ m, ‖(u i).X m‖ ^ 2 ∂Fano.uniform (u i).M)) := by
  obtain ⟨c, hc, he, hp⟩ := encode_users (channel p) u h
  let a : Book := (d,List.ofFn c)
  have hu : users p a = fun i => (c i).user d := by
    funext i
    change ((List.ofFn c).getI i.val).user d = (c i).user d
    rw [List.getI_eq_getElem _ (by simp), List.getElem_ofFn]
  refine ⟨a, rfl, ?_⟩
  rw [hu]
  exact ⟨Finset.prod_congr rfl fun i _ => (Raw.card (c i) d).trans (hc i), he, hp⟩

end Networks.ICSum.Variable
