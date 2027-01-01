import Networks.NoisyPacking
import Networks.NoisyCode

/-! Independent block books. A proposal and its acceptance seed are a
single entry, independent of all the transmitted words. -/

noncomputable section
namespace Networks.NoisyPacking

open Letters.Channel MeasureTheory ProbabilityTheory NoisyCode
open scoped ENNReal Classical

variable {ι : Type} {L : ι → ℕ} {n b m : ℕ}

abbrev Noise (ι : Type) (n : ℕ) := (ι → Space n) × Space n
abbrev Inputs (ι : Type) (n : ℕ) := Space n × (ι → Space n)
abbrev Raw (ι : Type) (n : ℕ) := Noise ι n × Inputs ι n
abbrev Proposals (L : ι → ℕ) (n : ℕ) := ∀ i, Label L i → Space n × ℝ
abbrev InputsTable (L : ι → ℕ) (n m : ℕ) :=
  (Fin (m + 1) → Space n) × ((i : ι) → Label L i → Space n)
abbrev ProposalTable (L : ι → ℕ) (n : ℕ) :=
  ∀ i, Label L i → Label L i → Space n × ℝ
abbrev Table (L : ι → ℕ) (n m : ℕ) := InputsTable L n m × ProposalTable L n
abbrev Block (L : ι → ℕ) (n m : ℕ) := Noise ι n × Table L n m
abbrev Sample (L : ι → ℕ) (b n m : ℕ) := Fin (b + 1) → Block L n m

/-- Turn the random entries into the deterministic book used by the code. -/
def toBook (x : Fin (b + 1) → Table L n m) : Book ι L b n m where
  source j a := (x j).1.1 a
  relay j i k := (x j).1.2 i k
  reproduction j i k l := ((x j).2 i k l).1
  seed j i k l := ((x j).2 i k l).2

def book (w : Sample L b n m) : Book ι L b n m := toBook (fun j => (w j).2)

/-- The entries read at a prescribed message and previous row. -/
def readBlock (a : Fin (m + 1)) (k : Row L) (w : Block L n m) :
    Raw ι n × Proposals L n :=
  ((w.1, w.2.1.1 a, fun i => w.2.1.2 i (k i)), fun i => w.2.2 i (k i))

variable [Fintype ι]

abbrev noiseLaw (ι : Type) [Fintype ι] (n : ℕ) : Measure (Noise ι n) :=
  (Measure.pi fun _ : ι => stdGaussian (Space n)).prod (stdGaussian (Space n))

abbrev inputLaw (P : Measure (Space n)) : Measure (Inputs ι n) :=
  P.prod (Measure.pi fun _ : ι => P)

abbrev rawLaw (P : Measure (Space n)) : Measure (Raw ι n) :=
  (noiseLaw ι n).prod (inputLaw P)

abbrev proposalLaw (L : ι → ℕ) (Q : ι → Measure (Space n)) : Measure (Proposals L n) :=
  Measure.pi fun i => Measure.pi fun _ : Label L i => (Q i).prod NoisyCover.uniformSeed

abbrev inputsTableLaw (L : ι → ℕ) (m : ℕ) (P : Measure (Space n)) :
    Measure (InputsTable L n m) :=
  (Measure.pi fun _ : Fin (m + 1) => P).prod
    (Measure.pi fun i => Measure.pi fun _ : Label L i => P)

abbrev proposalTableLaw (L : ι → ℕ) (Q : ι → Measure (Space n)) :
    Measure (ProposalTable L n) :=
  Measure.pi fun i => Measure.pi fun _ : Label L i =>
    Measure.pi fun _ : Label L i => (Q i).prod NoisyCover.uniformSeed

abbrev tableLaw (L : ι → ℕ) (m : ℕ) (P : Measure (Space n)) (Q : ι → Measure (Space n)) :
    Measure (Table L n m) :=
  (inputsTableLaw L m P).prod (proposalTableLaw L Q)

abbrev blockLaw (L : ι → ℕ) (m : ℕ) (P : Measure (Space n)) (Q : ι → Measure (Space n)) :
    Measure (Block L n m) :=
  (noiseLaw ι n).prod (tableLaw L m P Q)

abbrev sampleLaw (L : ι → ℕ) (b m : ℕ) (P : Measure (Space n)) (Q : ι → Measure (Space n)) :
    Measure (Sample L b n m) :=
  Measure.pi fun _ : Fin (b + 1) => blockLaw L m P Q

variable (P : Measure (Space n)) (Q : ι → Measure (Space n))
    [IsProbabilityMeasure P] [∀ i, IsProbabilityMeasure (Q i)]

/-- A fixed previous row addresses independent input and proposal entries
with the same laws for every choice of its labels. -/
theorem measurePreserving_readBlock (a : Fin (m + 1)) (k : Row L) :
    MeasurePreserving (readBlock (n := n) a k) (blockLaw L m P Q)
      ((rawLaw (ι := ι) P).prod (proposalLaw L Q)) := by
  have hx : MeasurePreserving (fun w : InputsTable L n m =>
      (w.1 a, fun i => w.2 i (k i))) (inputsTableLaw L m P) (inputLaw (ι := ι) P) :=
    (measurePreserving_eval (fun _ : Fin (m + 1) => P) a).prod
      (measurePreserving_pi _ _ (f := fun i => Function.eval (k i))
        fun i => measurePreserving_eval (fun _ : Label L i => P) _)
  have hy : MeasurePreserving (fun w : ProposalTable L n => fun i => w i (k i))
      (proposalTableLaw L Q) (proposalLaw L Q) :=
    measurePreserving_pi _ _ (f := fun i => Function.eval (k i)) fun i =>
      measurePreserving_eval (fun _ : Label L i => Measure.pi fun _ : Label L i =>
        (Q i).prod NoisyCover.uniformSeed) _
  exact (measurePreserving_prodAssoc (noiseLaw ι n) (inputLaw (ι := ι) P)
    (proposalLaw L Q)).symm.comp ((MeasurePreserving.id (noiseLaw ι n)).prod (hx.prod hy))

/-- The block ensemble is equivalently an independent physical noise
sequence and an independent book sequence. -/
theorem measurePreserving_noise_table (L : ι → ℕ) (b m : ℕ) :
    MeasurePreserving (fun w : Sample L b n m => (fun j => (w j).1, fun j => (w j).2))
      (sampleLaw L b m P Q) ((Measure.pi fun _ : Fin (b + 1) => noiseLaw ι n).prod
        (Measure.pi fun _ : Fin (b + 1) => tableLaw L m P Q)) :=
  measurePreserving_arrowProdEquivProdArrow _ _ _ _ _

abbrev Fresh (ι : Type) (n : ℕ) := Inputs ι n × (ι → Space n)

abbrev freshLaw (P : Measure (Space n)) (Q : ι → Measure (Space n)) : Measure (Fresh ι n) :=
  (inputLaw P).prod (Measure.pi Q)

/-- Each cut refreshes the source and both entries on the source side.
The other entries and the observed destination word are kept fixed. -/
def splice (S : Finset ι) (x : ScoreInput ι n) (v : Fresh ι n) : ScoreInput ι n :=
  (v.1.1, refresh (↑S) x.2.1 v.1.2, refresh (↑S) x.2.2.1 v.2, x.2.2.2)

omit [Fintype ι] in
theorem measurable_splice (S : Finset ι) (x : ScoreInput ι n) : Measurable (splice S x) := by
  refine (measurable_fst.comp measurable_fst).prodMk (Measurable.prodMk ?_
    (Measurable.prodMk ?_ measurable_const))
  · refine measurable_pi_iff.mpr fun i => ?_
    by_cases h : i ∈ (↑S : Set ι)
    · simp only [refresh_of_mem _ _ h]
      fun_prop
    · simp only [refresh_of_notMem _ _ h]
      exact measurable_const
  · refine measurable_pi_iff.mpr fun i => ?_
    by_cases h : i ∈ (↑S : Set ι)
    · simp only [refresh_of_mem _ _ h]
      fun_prop
    · simp only [refresh_of_notMem _ _ h]
      exact measurable_const

/-- All candidate words, before retaining just the source-side entries. -/
def readFresh (a : Fin (m + 1)) (k l : Row L) (w : Block L n m) : Fresh ι n :=
  ((w.2.1.1 a, fun i => w.2.1.2 i (k i)), fun i => (w.2.2 i (k i) (l i)).1)

theorem measurePreserving_readFresh (a : Fin (m + 1)) (k l : Row L) :
    MeasurePreserving (readFresh (n := n) a k l) (blockLaw L m P Q) (freshLaw P Q) := by
  have hp : MeasurePreserving (fun w : Proposals L n => fun i => (w i (l i)).1)
      (proposalLaw L Q) (Measure.pi Q) :=
    measurePreserving_pi _ _ (f := fun i (r : Label L i → Space n × ℝ) => (r (l i)).1) fun i =>
      measurePreserving_fst.comp (measurePreserving_eval
        (fun _ : Label L i => (Q i).prod NoisyCover.uniformSeed) _)
  exact (measurePreserving_snd.prod hp).comp (measurePreserving_readBlock P Q a k)

end Networks.NoisyPacking
