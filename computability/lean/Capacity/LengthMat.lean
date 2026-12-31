import Capacity.LengthDefs

/-! Closure of uniformly computable rational matrix entries under matrix operations. -/

namespace Capacity.LengthGrid

open Matrix

def sumCode {A : Type} (f : A → ℕ → QCode) (a : A) : ℕ → QCode
  | 0 => (0, 0, 0)
  | n + 1 => QCode.add (sumCode f a n) (f a n)

theorem sumCode_comp {A : Type} [Primcodable A] {f : A → ℕ → QCode}
    (hf : Computable₂ f) : Computable₂ (sumCode f) := by
  have step : Computable₂ (fun p : A × ℕ => fun s : ℕ × QCode =>
      QCode.add s.2 (f p.1 s.1)) :=
    Computable₂.mk (QCode.add_comp.comp (Computable.snd.comp Computable.snd)
      (hf.comp (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd)))
  refine Computable₂.mk ((Computable.nat_rec Computable.snd
    (Computable.const (0, 0, 0)) step).of_eq fun p => ?_)
  induction p.2 with
  | zero => rfl
  | succ n ih => exact congrArg (fun x => QCode.add x (f p.1 n)) ih

theorem sumCode_val {A : Type} (f : A → ℕ → QCode) (a : A) (n : ℕ) :
    ((sumCode f a n).val : ℝ) = ∑ j : Fin n, ((f a j).val : ℝ) := by
  induction n with
  | zero => simp [sumCode, QCode.val]
  | succ n ih => simp [sumCode, ih, Fin.sum_univ_castSucc, Rat.cast_add]

variable {A : Type} [Primcodable A] {n : A → ℕ} {M N : ∀ a, Mat (n a)}

theorem MatrixComputable.add (hM : MatrixComputable M) (hN : MatrixComputable N) :
    MatrixComputable (fun a => M a + N a) := by
  obtain ⟨f, hf, f_val⟩ := hM
  obtain ⟨g, hg, g_val⟩ := hN
  refine ⟨fun p => QCode.add (f p) (g p), QCode.add_comp.comp hf hg, ?_⟩
  intro a i j
  rw [QCode.val_add, Rat.cast_add, f_val, g_val]
  rfl

theorem MatrixComputable.mul (hM : MatrixComputable M) (hN : MatrixComputable N)
    (hn : Computable n) : MatrixComputable (fun a => M a * N a) := by
  obtain ⟨f, hf, f_val⟩ := hM
  obtain ⟨g, hg, g_val⟩ := hN
  let term (p : A × ℕ × ℕ) (k : ℕ) := QCode.mul (f (p.1, p.2.1, k)) (g (p.1, k, p.2.2))
  have p_arg : Computable (fun p : (A × ℕ × ℕ) × ℕ => p.1.1) :=
    Computable.fst.comp Computable.fst
  have p_row : Computable (fun p : (A × ℕ × ℕ) × ℕ => p.1.2.1) :=
    (Computable.fst.comp Computable.snd).comp Computable.fst
  have p_col : Computable (fun p : (A × ℕ × ℕ) × ℕ => p.1.2.2) :=
    (Computable.snd.comp Computable.snd).comp Computable.fst
  have hterm : Computable₂ term :=
    Computable₂.mk (QCode.mul_comp.comp
      (hf.comp (p_arg.pair (p_row.pair Computable.snd)))
      (hg.comp (p_arg.pair (Computable.snd.pair p_col))))
  refine ⟨fun p => sumCode term p (n p.1),
    (sumCode_comp hterm).comp Computable.id (hn.comp Computable.fst), ?_⟩
  intro a i j
  change _ = ∑ k : Fin (n a), M a i k * N a k j
  rw [sumCode_val]
  exact Finset.sum_congr rfl fun k _ => by
    simp only [term, QCode.val_mul, Rat.cast_mul, f_val, g_val]

theorem MatrixComputable.transpose (hM : MatrixComputable M) :
    MatrixComputable (fun a => (M a)ᵀ) := by
  obtain ⟨f, hf, f_val⟩ := hM
  refine ⟨fun p => f (p.1, p.2.2, p.2.1), hf.comp (Computable.fst.pair
    ((Computable.snd.comp Computable.snd).pair (Computable.fst.comp Computable.snd))), ?_⟩
  intro a i j
  exact f_val a j i

theorem MatrixComputable.one (n : A → ℕ) :
    MatrixComputable (fun a => (1 : Mat (n a))) := by
  let f (p : A × ℕ × ℕ) := if p.2.1 = p.2.2 then QCode.ofRat 1 else QCode.ofRat 0
  have hdiag : Computable (fun p : A × ℕ × ℕ => decide (p.2.1 = p.2.2)) :=
    Primrec.eq.decide.to_comp.comp (Computable.fst.comp Computable.snd)
      (Computable.snd.comp Computable.snd)
  refine ⟨f, (hdiag.cond (Computable.const (QCode.ofRat 1))
    (Computable.const (QCode.ofRat 0))).of_eq ?_, ?_⟩
  · intro p
    by_cases h : p.2.1 = p.2.2 <;> simp [f, h]
  · intro a i j
    simp only [f, Matrix.one_apply, Fin.ext_iff]
    split <;> simp

theorem MatrixComputable.trace (hM : MatrixComputable M) (hn : Computable n) :
    ∃ f : A → QCode, Computable f ∧ ∀ a, ((f a).val : ℝ) = (M a).trace := by
  obtain ⟨f, hf, f_val⟩ := hM
  let diag (a : A) (j : ℕ) := f (a, j, j)
  have hdiag : Computable₂ diag :=
    Computable₂.mk (hf.comp (Computable.fst.pair (Computable.snd.pair Computable.snd)))
  refine ⟨fun a => sumCode diag a (n a),
    (sumCode_comp hdiag).comp Computable.id hn, ?_⟩
  intro a
  rw [sumCode_val, Matrix.trace]
  exact Finset.sum_congr rfl fun i _ => f_val a i i

end Capacity.LengthGrid
