import Networks.BlockSpace
import Networks.FullRelayModel
import Networks.NoisyCoverSelect
import Networks.NoisyCoverAccept
import Networks.NoisyPath

/-!
A fixed noisy network coding book, with one message sent across all blocks.
Each relay selects its next label by scanning the reproduction words of its
current label. The sink scans messages for which some complete path passes
all block tests.
-/

noncomputable section

namespace Networks.NoisyCode

open Letters.Channel MeasureTheory
open scoped ENNReal

variable {ι : Type} {L : ι → ℕ} {b n m : ℕ}

abbrev Label (L : ι → ℕ) (i : ι) := Fin (L i + 1)
abbrev Row (L : ι → ℕ) := NoisyPath.Row (Label L)
abbrev Path (L : ι → ℕ) (b : ℕ) := NoisyPath.Path (Label L) (b + 1)

/-- The random ensemble supplies these finite arrays. Fixing the arrays,
including the acceptance seeds, gives a deterministic code. -/
structure Book (ι : Type) (L : ι → ℕ) (b n m : ℕ) where
  source : Fin (b + 1) → Fin (m + 1) → Space n
  relay : Fin (b + 1) → (i : ι) → Label L i → Space n
  reproduction : Fin (b + 1) → (i : ι) → Label L i → Label L i → Space n
  seed : Fin (b + 1) → (i : ι) → Label L i → Label L i → ℝ

abbrev MarkInput (n : ℕ) := (Space n × Space n × Space n) × ℝ
abbrev ScoreInput (ι : Type) (n : ℕ) := Space n × (ι → Space n) × (ι → Space n) × Space n

structure Rule (ι : Type) (b n : ℕ) where
  mark : Fin (b + 1) → ι → MarkInput n → Bool
  measurable_mark : ∀ j i, Measurable (mark j i)
  pass : Fin (b + 1) → Set (ScoreInput ι n)
  measurable_pass : ∀ j, MeasurableSet (pass j)

/-- Coordinate order at a relay is its transmitted word, its observed word,
its proposed reproduction, and the seed. -/
def rejectionMark {density : Fin (b + 1) → ι → Space n × Space n × Space n → ℝ≥0∞}
    (threshold : Fin (b + 1) → ι → ℝ≥0∞) (j : Fin (b + 1)) (i : ι) :
    MarkInput n → Bool :=
  fun p => (NoisyCover.thresholdMark (NoisyCover.clippedAcceptance (density j i)
    (threshold j i)) p).2

theorem measurable_rejectionMark
    {density : Fin (b + 1) → ι → Space n × Space n × Space n → ℝ≥0∞}
    (hd : ∀ j i, Measurable (density j i)) (threshold : Fin (b + 1) → ι → ℝ≥0∞)
    (j : Fin (b + 1)) (i : ι) :
    Measurable (rejectionMark (density := density) threshold j i) :=
  measurable_snd.comp (NoisyCover.measurable_thresholdMark
    (NoisyCover.measurable_clippedAcceptance (hd j i) _))

/-- The state used when encoding or testing block `j`. -/
def previous (a : Path L b) : Fin (b + 1) → Row L :=
  Fin.cases (fun _ => 0) (fun j => a j.castSucc)

@[simp] theorem previous_zero (a : Path L b) : previous a 0 = fun _ => 0 := rfl

@[simp] theorem previous_succ (a : Path L b) (j : Fin b) :
    previous a j.succ = a j.castSucc := by simp [previous]

namespace Book

variable (B : Book ι L b n m) (T : Rule ι b n)

def accepted (j : Fin (b + 1)) (i : ι) (k : Label L i) (y : Space n) :
    Option (Label L i) :=
  NoisyCover.firstAccepted fun l =>
    T.mark j i ((B.relay j i k, y, B.reproduction j i k l), B.seed j i k l)

/-- When no proposal passes, the relay continues with the zero label. -/
def select (j : Fin (b + 1)) (i : ι) (k : Label L i) (y : Space n) : Label L i :=
  (B.accepted T j i k y).getD 0

theorem measurable_getD_firstAccepted {Ω : Type*} [MeasurableSpace Ω] {q : ℕ}
    (fallback : Fin q) {a : Ω → Fin q → Bool} (ha : ∀ j, Measurable (fun ω => a ω j)) :
    Measurable (fun ω => (NoisyCover.firstAccepted (a ω)).getD fallback) := by
  refine measurable_to_countable' (f := fun ω => (NoisyCover.firstAccepted (a ω)).getD fallback) ?_
  intro k
  change MeasurableSet {ω | (NoisyCover.firstAccepted (a ω)).getD fallback = k}
  have he : {ω | (NoisyCover.firstAccepted (a ω)).getD fallback = k} =
      ⋃ r : Option (Fin q), ⋃ (_ : r.getD fallback = k),
        {ω | NoisyCover.firstAccepted (a ω) = r} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, hr, hh⟩ => hh.symm ▸ hr⟩
  rw [he]
  exact MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun _ =>
    NoisyCover.measurableSet_firstAccepted_eq ha r

theorem measurable_select (j : Fin (b + 1)) (i : ι) (k : Label L i) :
    Measurable (B.select T j i k) := by
  apply measurable_getD_firstAccepted
  intro l
  exact (T.measurable_mark j i).comp
    ((measurable_const.prodMk (measurable_id.prodMk measurable_const)).prodMk measurable_const)

/-- A relay reads its own received blocks in order. `k` counts the complete
blocks it has read. -/
def localState (i : ι) (y : Fin (b + 1) → Space n) :
    (k : ℕ) → k ≤ b + 1 → Label L i
  | 0, _ => 0
  | k + 1, hk =>
    B.select T ⟨k, Nat.lt_of_succ_le hk⟩ i
      (localState i y k (Nat.le_of_succ_le hk)) (y ⟨k, Nat.lt_of_succ_le hk⟩)

theorem localState_congr (i : ι) (k : ℕ) (hk : k ≤ b + 1)
    (x y : Fin (b + 1) → Space n) (h : ∀ j : Fin (b + 1), j.val < k → x j = y j) :
    B.localState T i x k hk = B.localState T i y k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [localState, localState, ih _ (fun j hj => h j (Nat.lt_succ_of_lt hj))]
    rw [h _ (Nat.lt_succ_self k)]

/-- A function on a finite parameter and a measurable input is measurable
if every section in the input is measurable. -/
theorem measurable_finite_section {α β γ Ω : Type*}
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace Ω]
    {f : α → β → γ} (hf : ∀ a, Measurable (f a))
    {a : Ω → α} (ha : Measurable a) {z : Ω → β} (hz : Measurable z) :
    Measurable (fun ω => f (a ω) (z ω)) := by
  intro s hs
  have he : (fun ω => f (a ω) (z ω)) ⁻¹' s =
      ⋃ k : α, ({ω | a ω = k} ∩ (fun ω => f k (z ω)) ⁻¹' s) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨a ω, rfl, h⟩, fun ⟨k, hk, h⟩ => hk.symm ▸ h⟩
  rw [he]
  exact MeasurableSet.iUnion fun k =>
    (ha (measurableSet_singleton k)).inter ((hf k |>.comp hz) hs)

theorem measurable_localState (i : ι) (k : ℕ) (hk : k ≤ b + 1) :
    Measurable (fun y => B.localState T i y k hk) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    rw [show (fun y => B.localState T i y (k + 1) hk) =
        (fun y => B.select T ⟨k, Nat.lt_of_succ_le hk⟩ i
          (B.localState T i y k (Nat.le_of_succ_le hk)) (y ⟨k, Nat.lt_of_succ_le hk⟩)) by
      funext y
      rw [localState]]
    exact measurable_finite_section (B.measurable_select T _ i) (ih _)
      (measurable_pi_apply _)

/-- The relay transmits at the state set by the completed earlier blocks. -/
def relayBlocks (i : ι) (y : Fin (b + 1) → Space n) (j : Fin (b + 1)) : Space n :=
  B.relay j i (B.localState T i y j.val j.isLt.le)

theorem measurable_relayBlocks (i : ι) : Measurable (B.relayBlocks T i) :=
  Measurable.of_eval fun j =>
    (measurable_of_finite (B.relay j i)).comp (B.measurable_localState T i j.val j.isLt.le)

theorem relayBlocks_congr (i : ι) (j : Fin (b + 1)) (x y : Fin (b + 1) → Space n)
    (h : ∀ s < j, x s = y s) : B.relayBlocks T i x j = B.relayBlocks T i y j :=
  congrArg (B.relay j i) (B.localState_congr T i j.val j.isLt.le x y h)

/-- The book entries tested for a putative message and path. -/
def candidate (y : Fin (b + 1) → Space n) (a : Fin (m + 1)) (p : Path L b)
    (j : Fin (b + 1)) : ScoreInput ι n :=
  (B.source j a, fun i => B.relay j i (previous p j i),
    fun i => B.reproduction j i (previous p j i) (p j i), y j)

def passes (y : Fin (b + 1) → Space n) (a : Fin (m + 1)) (p : Path L b) : Prop :=
  ∀ j, B.candidate y a p j ∈ T.pass j

def qualifies (y : Fin (b + 1) → Space n) (a : Fin (m + 1)) : Prop :=
  ∃ p : Path L b, B.passes T y a p

def decodeBlocks (y : Fin (b + 1) → Space n) : Fin (m + 1) :=
  open Classical in (NoisyCover.firstAccepted fun a => decide (B.qualifies T y a)).getD 0

theorem measurableSet_passes (a : Fin (m + 1)) (p : Path L b) :
    MeasurableSet {y | B.passes T y a p} := by
  have he : {y | B.passes T y a p} = ⋂ j, {y | B.candidate y a p j ∈ T.pass j} := by
    ext y
    simp [passes]
  rw [he]
  exact MeasurableSet.iInter fun j =>
    (measurable_const.prodMk (measurable_const.prodMk
      (measurable_const.prodMk (measurable_pi_apply j)))) (T.measurable_pass j)

variable [Fintype ι]

theorem measurableSet_qualifies (a : Fin (m + 1)) :
    MeasurableSet {y | B.qualifies T y a} := by
  have he : {y | B.qualifies T y a} = ⋃ p : Path L b, {y | B.passes T y a p} := by
    ext y
    simp [qualifies]
  rw [he]
  exact MeasurableSet.iUnion fun p => B.measurableSet_passes T a p

theorem measurable_decodeBlocks : Measurable (B.decodeBlocks T) := by
  classical
  unfold decodeBlocks
  apply measurable_getD_firstAccepted
  intro a
  have he : (fun y => decide (B.qualifies T y a)) =
      (fun y => if B.qualifies T y a then true else false) := by
    funext y
    by_cases h : B.qualifies T y a <;> simp [h]
  rw [he]
  exact measurable_const.ite (B.measurableSet_qualifies T a) measurable_const

omit [Fintype ι] in
/-- If the true message has a passing path and every wrong message fails
all paths, the sink outputs the true message. -/
theorem decodeBlocks_eq_of_unique {y : Fin (b + 1) → Space n} {a : Fin (m + 1)}
    (h : B.qualifies T y a) (hu : ∀ z ≠ a, ¬ B.qualifies T y z) :
    B.decodeBlocks T y = a := by
  classical
  have he : NoisyCover.firstAccepted (fun z => decide (B.qualifies T y z)) = some a :=
    NoisyCover.firstAccepted_eq_some_iff.mpr ⟨by simp [h], fun z hz => by
      simp [hu z (ne_of_lt hz)]⟩
  simp [decodeBlocks, he]

/-- Operate the fixed book on the scalar channel for `(b+1)*n` uses. -/
def code : RelayCode ι ((b + 1) * n) where
  M := Fin (m + 1)
  send := fun a => packBlock (fun j => B.source j a)
  relay := fun i y => packBlock (B.relayBlocks T i (fun j => splitBlock j y))
  measurable_relay := fun i => measurable_packBlock.comp ((B.measurable_relayBlocks T i).comp
    (Measurable.of_eval measurable_splitBlock))
  strict := fun i => packBlock_strict (B.relayBlocks T i) (B.relayBlocks_congr T i)
  decode := fun y => B.decodeBlocks T (fun j => splitBlock j y)
  measurable_decode := (B.measurable_decodeBlocks T).comp
    (Measurable.of_eval measurable_splitBlock)

theorem code_peak (hs : ∀ j a, ‖B.source j a‖ ^ 2 ≤ (n : ℝ))
    (hr : ∀ j i k, ‖B.relay j i k‖ ^ 2 ≤ (n : ℝ)) : (B.code T).peak :=
  ⟨fun a => packBlock_energy _ (fun j => hs j a),
    fun i _y => packBlock_energy _ (fun j => hr j i _)⟩

@[simp] theorem code_card : Fintype.card (B.code T).M = m + 1 := by
  change Fintype.card (Fin (m + 1)) = _
  rw [Fintype.card_fin]

@[simp] theorem code_rate :
    (B.code T).rate = Real.log (m + 1) / (((b + 1) * n : ℕ) : ℝ) := by
  change Real.log (Fintype.card (Fin (m + 1))) / (((b + 1) * n : ℕ) : ℝ) = _
  rw [Fintype.card_fin]
  simp

end Book
end Networks.NoisyCode
