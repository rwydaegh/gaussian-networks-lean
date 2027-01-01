import Networks.MatrixObservation
import Networks.MatrixCompileTape
import Networks.MatrixTapePacked
import Networks.MatrixTapeTrace

/-! A single bounded counter printer determines the system for both
directions of the rank-body theorem. -/
noncomputable section
namespace Networks.MatrixSample
open MatrixProgram MatrixCompile MatrixPrinted MatrixAdmission MatrixWord
open scoped Matrix
variable {d k n B : ℕ} {Q κ : Type}

structure Runs (p : Fixed Q (Symbol d k) κ) (L : ℕ) (s : Seeds d k)
    extends Prints p L s where
  admissible : ∀ n, Tape.Admissible (path n)
  exact : ∀ n t, t < L*2^n-1 → (path n).script t = .clear →
    ∃ row ∈ MatrixRender.rows (s n), Emits (path n).script t row

def Printer [DecidableEq κ] (c : Command κ (Symbol d k)) (input : κ) (s : Seeds d k) : Prop :=
  ∃ (rows : ℕ → List (MatrixCompile.SignedRow (Symbol d k))) (C r : ℕ),
    (∀ n, (MatrixRender.rows (s n)).Perm (rows n)) ∧
    ∀ n, ∃ xs w, c.Exec ((c.compile input).inputValue n) xs w ∧
      xs.filter Op.active = rowCodes (rows n) ∧ xs.length ≤ C * (n+2)^r

theorem runs_of_printer [DecidableEq κ] (c : Command κ (Symbol d k)) (input : κ) (s : Seeds d k)
    (h : Printer c input s) : ∃ L, Nonempty (Runs ((c.compile input).fixed L) L s) := by
  obtain ⟨rows, C, r, hperm, h⟩ := h
  obtain ⟨L,hL,hrows⟩ := c.exists_clock input rows C r h
  let p := c.compile input
  have hcover := fun n row hr => (hrows n).2.1 row ((hperm n).mem_iff.mp hr)
  have hevery (n t : ℕ) (ht : t < L*2^n-1) (hc : (p.path hL n).script t = .clear) :
      ∃ row ∈ MatrixRender.rows (s n), Emits (p.path hL n).script t row := by
    obtain ⟨row,hr,he⟩ := (hrows n).2.2 t ht hc
    exact ⟨row,(hperm n).mem_iff.mpr hr,he⟩
  refine ⟨L, ⟨⟨⟨hL, p.path hL, hcover⟩, ?_, hevery⟩⟩⟩
  intro n
  refine ⟨fun i t ht => p.path_value_mem hL n (hrows n).1 i ht,
    fun i t _ => p.path_value_gap hL n i t, ?_⟩
  intro q hq
  obtain ⟨hs,ho,hm,hb⟩ := p.untested L (q := q) hq
  exact ⟨hs.symm, ho.symm, funext fun i => congrArg (fun z : ℚ => (z:ℝ)) (hm i).symm,
    funext fun i => congrArg (Fixed.value (L*2^n)) (hb i).symm⟩

def Complete (g : Names d) (s : Seeds d k) : Prop :=
  ∀ n u, Language g (List.ofFn u) → (s n).Perfect u

def chunk (g : Names d) (i k B : ℕ) (l : Fin B) (jr : Fin d × Fin k) : Bool :=
  MatrixAdmission.bits (g i jr.1) (k*l.val+jr.2.val)

theorem chunk_eq (g : Names d) (i k : ℕ) (h : n+1 ≤ B) :
    Tape.prefixBits h (chunk g i k B) = MatrixWord.encode (word k (n+1) (g i)) := by
  funext q
  obtain ⟨l,r,j,rfl⟩ := index_surjective q
  rw [Tape.prefixBits_index, encode_at]
  exact (testBit_prefixNumerator (MatrixAdmission.bits (g i j)) k (k*l.val) r).symm

theorem perfect_prefix {g : Names d} {s : Seeds d k} (h : Complete g s)
    (i : ℕ) (hB : n+1 ≤ B) :
    (s n).Perfect (Tape.prefixBits hB (chunk g i k B)) := by
  rw [chunk_eq]
  exact h n _ ⟨(i,k*(n+1)), serial_word g i k (n+1)⟩

end Networks.MatrixSample
#print axioms Networks.MatrixSample.runs_of_printer
#print axioms Networks.MatrixSample.perfect_prefix
