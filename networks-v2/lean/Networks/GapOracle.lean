import Networks.GapDecision

/-!
A single oracle program runs on a finite network input. Each query supplies a
precision and returns an approximation to the cut-set value of that input.
A uniform computable name on the constructed family can answer the queries.
-/

namespace Networks.GapOracle

open Capacity

/-- Error at most `2⁻ᵏ` for the query at precision `k`. -/
def FastName (value : ℝ) (oracle : ℕ → QCode) : Prop :=
  ∀ k, |((oracle k).val : ℝ) - value| ≤ (1/2 : ℝ)^k

/-- A deterministic oracle machine with natural-number work states. The
state stores the input and all work data. `output` returns `some` when the
machine halts. Otherwise `query` selects either an ordinary step or a query
at the returned precision. `receive` continues with the rational answer. -/
structure Program (α β : Type*) [Primcodable α] [Primcodable β] where
  start : α → ℕ
  output : ℕ → Option β
  query : ℕ → Option ℕ
  advance : ℕ → ℕ
  receive : ℕ × QCode → ℕ
  start_comp : Computable start
  output_comp : Computable output
  query_comp : Computable query
  advance_comp : Computable advance
  receive_comp : Computable receive

namespace Program

variable {α β : Type*} [Primcodable α] [Primcodable β]

private def step (program : Program α β) (oracle : ℕ → QCode) (s : ℕ) : ℕ :=
  Option.casesOn (program.query s) (program.advance s) (fun k => program.receive (s, oracle k))

private def state (program : Program α β) (oracle : ℕ → QCode) (input : α) (t : ℕ) : ℕ :=
  Nat.rec (program.start input) (fun _ s => program.step oracle s) t

/-- The machine returns the output at its first halting state, if any. -/
def run (program : Program α β) (oracle : ℕ → QCode) (input : α) : Part β :=
  Nat.rfindOpt (fun t => program.output (program.state oracle input t))

private theorem step_comp (program : Program α β) {name : ℕ × ℕ → QCode}
    (hname : Computable name) :
    Computable (fun p : ℕ × ℕ => program.step (fun k => name (p.1, k)) p.2) := by
  apply Computable.option_casesOn (program.query_comp.comp Computable.snd)
    (program.advance_comp.comp Computable.snd)
  exact Computable₂.mk (program.receive_comp.comp
    ((Computable.snd.comp Computable.fst).pair
      (hname.comp ((Computable.fst.comp Computable.fst).pair Computable.snd))))

/-- Simulate all queries using one computable two-argument name. The first
argument indexes the network construction and the second is the precision. -/
theorem run_partrec (program : Program α β) {build : ℕ → α} (hbuild : Computable build)
    {name : ℕ × ℕ → QCode} (hname : Computable name) :
    Partrec (fun n => program.run (fun k => name (n, k)) (build n)) := by
  have hstep : Computable₂ (fun p : ℕ × ℕ => fun ts : ℕ × ℕ =>
      program.step (fun k => name (p.1, k)) ts.2) :=
    Computable₂.mk ((program.step_comp hname).comp
      ((Computable.fst.comp Computable.fst).pair (Computable.snd.comp Computable.snd)))
  have hstate : Computable (fun p : ℕ × ℕ =>
      program.state (fun k => name (p.1, k)) (build p.1) p.2) :=
    Computable.nat_rec Computable.snd (program.start_comp.comp (hbuild.comp Computable.fst)) hstep
  exact Partrec.rfindOpt (Computable₂.mk (program.output_comp.comp hstate))

end Program

variable {α : Type*} [Primcodable α]

/-- One oracle program gives the required approximation on every allowed
network and for every valid fast name of its cut-set value. The oracle
answers, output, and tolerance are in bits per use. -/
def HasApproximation (allowed : α → Prop) (capacityNats cutSetNats : α → ℝ)
    (tolerance : α → ℝ) : Prop :=
  ∃ program : Program α QCode, ∀ i, allowed i → ∀ oracle : ℕ → QCode,
    FastName (cutSetNats i / Real.log 2) oracle →
    ∃ q ∈ program.run oracle i, |(q.val : ℝ) - capacityNats i / Real.log 2| ≤ tolerance i

/-- A matching cut-set value and capacity in the halting case, and the
specified loss in the other case, rule out a gain-scale approximation even
with an oracle for the ordinary cut-set value of the input network. -/
theorem no_gain_scale_approximation {build : ℕ → α} (hbuild : Computable build)
    {allowed : α → Prop} (hallowed : ∀ n, allowed (build n))
    {nodeCount : α → ℕ} {G : ℕ → ℕ}
    (hG : Computable G) (hGpos : ∀ N, 1 ≤ G N)
    (hcount : Computable fun n => nodeCount (build n))
    (hcountPos : ∀ n, 0 < nodeCount (build n))
    {a : ℚ} (ha : 0 < a) {η : ℝ} (haBound : (a : ℝ) < η / (96 * Real.log 2))
    {capacityNats benchmarkNats : α → ℝ} {name : ℕ × ℕ → QCode}
    (hname : Computable name)
    (hfast : ∀ n k, |((name (n, k)).val : ℝ) - benchmarkNats (build n) / Real.log 2| ≤ (1/2 : ℝ)^k)
    (high : ∀ n, Halts n → capacityNats (build n) = benchmarkNats (build n))
    (low : ∀ n, ¬ Halts n → capacityNats (build n) ≤ benchmarkNats (build n) -
      η * (GapScale.scale (nodeCount (build n)) (G (nodeCount (build n))) : ℝ) / 32) :
    ¬ HasApproximation allowed capacityNats benchmarkNats
      (fun i => (a : ℝ) * (GapScale.scale (nodeCount i) (G (nodeCount i)) : ℝ)) := by
  rintro ⟨program, hacc⟩
  exact GapDecision.no_gain_scale_approximation
    (build := id) (allowed := fun _ => True) (nodeCount := fun n => nodeCount (build n))
    (capacityNats := fun n => capacityNats (build n))
    (benchmarkNats := fun n => benchmarkNats (build n))
    Computable.id (fun _ => trivial) hG hGpos hcount hcountPos ha haBound hname hfast high low
    ⟨_, program.run_partrec hbuild hname,
      fun n _ => hacc (build n) (hallowed n) (fun k => name (n, k)) (hfast n)⟩

/-- One oracle program decides on every allowed network whether its capacity
equals its cut-set bound. -/
def HasSaturationDecider (allowed : α → Prop) (capacityNats cutSetNats : α → ℝ) : Prop :=
  ∃ program : Program α Bool, ∀ i, allowed i → ∀ oracle : ℕ → QCode,
    FastName (cutSetNats i / Real.log 2) oracle →
    ∃ b ∈ program.run oracle i, (b = true ↔ capacityNats i = cutSetNats i)

/-- On the promised instances, access to the cut-set value leaves the two
cases undecidable. A strict loss in the negative branch suffices. -/
theorem no_saturation_decider {build : ℕ → α} (hbuild : Computable build)
    {allowed : α → Prop} (hallowed : ∀ n, allowed (build n))
    {capacityNats benchmarkNats : α → ℝ} {name : ℕ × ℕ → QCode} (hname : Computable name)
    (hfast : ∀ n, FastName (benchmarkNats (build n) / Real.log 2) (fun k => name (n, k)))
    (high : ∀ n, Halts n → capacityNats (build n) = benchmarkNats (build n))
    (low : ∀ n, ¬ Halts n → capacityNats (build n) < benchmarkNats (build n)) :
    ¬ HasSaturationDecider allowed capacityNats benchmarkNats := by
  rintro ⟨program, hcorrect⟩
  exact GapDecision.no_saturation_decider (build := id)
    (capacity := fun n => capacityNats (build n)) (benchmark := fun n => benchmarkNats (build n))
    Computable.id high low ⟨_, program.run_partrec hbuild hname,
      fun n => hcorrect (build n) (hallowed n) (fun k => name (n, k)) (hfast n)⟩

end Networks.GapOracle

#print axioms Networks.GapOracle.Program.run_partrec
#print axioms Networks.GapOracle.no_gain_scale_approximation
#print axioms Networks.GapOracle.no_saturation_decider
