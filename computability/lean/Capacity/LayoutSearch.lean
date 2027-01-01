import Mathlib.Computability.Partrec
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range

/-! Computable finite scans and search over encoded tables. -/

namespace Capacity.LayoutSearch

variable {α β : Type*}

/-- Sum the entries indexed by `0, …, n - 1`. -/
def sum (f : α → ℕ → ℕ) (a : α) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sum f a n + f a n

theorem sum_comp [Primcodable α] {f : α → ℕ → ℕ} (hf : Computable₂ f) :
    Computable₂ (sum f) := by
  have step : Computable₂ (fun p : α × ℕ => fun s : ℕ × ℕ => s.2 + f p.1 s.1) :=
    Computable₂.mk (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      (hf.comp (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd)))
  refine Computable₂.mk ((Computable.nat_rec Computable.snd (Computable.const 0) step).of_eq ?_)
  intro p
  induction p.2 with
  | zero => rfl
  | succ n ih => exact congrArg (fun x => x + f p.1 n) ih

theorem sum_eq (f : α → ℕ → ℕ) (a : α) (n : ℕ) :
    sum f a n = ∑ i ∈ Finset.range n, f a i := by
  induction n with
  | zero => simp [sum]
  | succ n ih => rw [sum, ih, Finset.sum_range_succ]

/-- Count the indices below `n` that pass the test. -/
def count (test : α → ℕ → Bool) (a : α) (n : ℕ) : ℕ :=
  sum (fun a i => bif test a i then 1 else 0) a n

theorem count_comp [Primcodable α] {test : α → ℕ → Bool} (htest : Computable₂ test) :
    Computable₂ (count test) :=
  sum_comp (Computable₂.mk (htest.cond (Computable.const 1) (Computable.const 0)))

theorem count_eq (test : α → ℕ → Bool) (a : α) (n : ℕ) :
    count test a n = ((Finset.range n).filter fun i => test a i = true).card := by
  rw [count, sum_eq, Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ => by cases test a i <;> simp

/-- Check the test at each index below `n`. -/
def all (test : α → ℕ → Bool) (a : α) : ℕ → Bool
  | 0 => true
  | n + 1 => all test a n && test a n

theorem all_comp [Primcodable α] {test : α → ℕ → Bool} (htest : Computable₂ test) :
    Computable₂ (all test) := by
  have step : Computable₂ (fun p : α × ℕ => fun s : ℕ × Bool => s.2 && test p.1 s.1) :=
    Computable₂.mk (Primrec.and.to_comp.comp (Computable.snd.comp Computable.snd)
      (htest.comp (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd)))
  refine Computable₂.mk ((Computable.nat_rec Computable.snd (Computable.const true) step).of_eq ?_)
  intro p
  induction p.2 with
  | zero => rfl
  | succ n ih => exact congrArg (fun b => b && test p.1 n) ih

theorem all_eq (test : α → ℕ → Bool) (a : α) (n : ℕ) :
    all test a n = true ↔ ∀ i < n, test a i = true := by
  induction n with
  | zero => simp [all]
  | succ n ih =>
    rw [all, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨prior, last⟩ i hi
      obtain h | rfl := Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)
      · exact prior i h
      · exact last
    · intro every
      exact ⟨fun i hi => every i (Nat.lt_succ_of_lt hi), every n (Nat.lt_succ_self n)⟩

/-- Look up a list entry, with a fixed result for indices outside the list. -/
def get (table : List β) (i : ℕ) (default : β) : β := table[i]?.getD default

theorem get_comp [Primcodable β] (default : β) :
    Computable₂ (fun (table : List β) i => get table i default) :=
  Computable₂.mk (Computable.option_getD Computable.list_getElem? (Computable.const default))

@[simp] theorem get_ofFn {n : ℕ} (f : Fin n → β) (i : Fin n) (default : β) :
    get (List.ofFn f) i.val default = f i := by
  simp [get, i.isLt]

/-- Read a bit from a finite table, padding with `false`. -/
def bit (table : List Bool) (i : ℕ) : Bool := get table i false

theorem bit_comp : Computable₂ bit := get_comp false

@[simp] theorem bit_ofFn {n : ℕ} (f : Fin n → Bool) (i : Fin n) :
    bit (List.ofFn f) i.val = f i :=
  get_ofFn f i false

/-- A computable test with a witness for every input has a computable selector. -/
theorem select [Primcodable α] [Primcodable β] {test : α × β → Bool}
    (htest : Computable test) (hex : ∀ a, ∃ b, test (a, b) = true) :
    ∃ f : α → β, Computable f ∧ ∀ a, test (a, f a) = true := by
  let candidate (a : α) (n : ℕ) : Option β :=
    (Encodable.decode n).bind fun b => bif test (a, b) then some b else none
  have hc : Computable₂ candidate :=
    Computable₂.mk (Computable.option_bind (Computable.decode.comp Computable.snd)
      (Computable₂.mk ((htest.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)).cond
        ((Primrec.option_some.to_comp).comp Computable.snd) (Computable.const none))))
  have dom (a : α) : (Nat.rfindOpt (candidate a)).Dom := by
    obtain ⟨b, hb⟩ := hex a
    exact Nat.rfindOpt_dom.mpr ⟨Encodable.encode b, b, by simp [candidate, hb]⟩
  let f (a : α) : β := (Nat.rfindOpt (candidate a)).get (dom a)
  have hf (a : α) : f a ∈ Nat.rfindOpt (candidate a) := Part.get_mem (dom a)
  refine ⟨f, (Partrec.rfindOpt hc).of_eq_tot hf, fun a => ?_⟩
  obtain ⟨n, hn⟩ := Nat.rfindOpt_spec (hf a)
  obtain ⟨b, _, hb⟩ := Option.mem_bind_iff.mp hn
  by_cases ht : test (a, b) = true
  · have eq : b = f a := by simpa [ht] using hb
    simpa [eq] using ht
  · simp [ht] at hb

end Capacity.LayoutSearch
