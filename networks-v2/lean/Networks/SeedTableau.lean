import Networks.SeedCircuit
import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.OutputToTape
import CslibFrontier.Computability.Circuit.Boolean.Tableau.Correct
import CslibFrontier.Computability.Circuit.Boolean.Tableau.Space
import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime

/-! Bounded-time word transducers as Boolean circuits. The final work tape records the
whole output word. Each output position supplies three flags for blank, false and true. -/

namespace Networks.SeedTableau

open Turing Turing.MultiTapeTM
open Cslib.Circuits.Boolean
open Networks.SeedCircuit

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]

/-- Number of wires, including the input wires. -/
def wireCount (k : ℕ) (State : Type) [Fintype State] (n T : ℕ) : ℕ :=
  n + Tableau.numGates k State T

/-- Gate code for the printer. At an input wire, the index is itself the input address. -/
noncomputable def gateCode (tm : MultiTapeTM k Bool State) (n T i : ℕ) :
    Option (Op × List ℕ) :=
  if i < n then none else some (Tableau.gateCode tm n T (i - n))

/-- Read the operation and its wire addresses from the tableau gate code. -/
def decodeCode {n : ℕ} : Op × List ℕ → Gate n
  | (.const b, _) => .const b
  | (.not, args) => .not (args.headD 0)
  | (.and, args) => .and (args.headD 0) (args.getD 1 0)
  | (.or, args) => .or (args.headD 0) (args.getD 1 0)

private theorem decodeCode_parents {n : ℕ} (p : Op × List ℕ)
    (hlen : p.2.length = signature.Arity p.1) :
    (decodeCode (n := n) p).parents = p.2 := by
  obtain ⟨op, args⟩ := p
  cases op <;> cases args with
  | nil => simp_all [decodeCode, Gate.parents]
  | cons a args =>
    cases args with
    | nil => simp_all [decodeCode, Gate.parents]
    | cons b args =>
      cases args <;> simp_all [decodeCode, Gate.parents]

private theorem decodeCode_eval {n : ℕ} (x : Fin n → Bool) (f : ℕ → Bool)
    (p : Op × List ℕ) (hlen : p.2.length = signature.Arity p.1) :
    Gate.eval x f (decodeCode p) =
      interpretation p.1 (fun i => p.2[i.val]?.elim false f) := by
  obtain ⟨op, args⟩ := p
  cases op <;> cases args with
  | nil => simp_all [decodeCode, Gate.eval, interpretation]
  | cons a args =>
    cases args with
    | nil => simp_all [decodeCode, Gate.eval, interpretation, signature]
    | cons b args =>
      cases args <;> simp_all [decodeCode, Gate.eval, interpretation, signature]

/-- The gate at a wire, in the vocabulary used by the sign-equation compiler. -/
noncomputable def gate (tm : MultiTapeTM k Bool State) (n T i : ℕ) : Gate n :=
  if hi : i < n then .input ⟨i, hi⟩ else decodeCode (Tableau.gateCode tm n T (i - n))

theorem gate_of_code (tm : MultiTapeTM k Bool State) (n T i : ℕ) :
    gate tm n T i =
      match gateCode tm n T i with
      | none => if hi : i < n then .input ⟨i, hi⟩ else .const false
      | some code => decodeCode code := by
  by_cases hi : i < n <;> simp [gate, gateCode, hi]

/-- The time tableau with explicit gates binding the input wires. -/
noncomputable def circuit (tm : MultiTapeTM k Bool State) (n T : ℕ) : Circuit n where
  n := wireCount k State n T
  gate i := gate tm n T i
  ordered := by
    intro i j hj
    have hi := i.isLt
    change i.val < n + Tableau.numGates k State T at hi
    by_cases h : i.val < n
    · simp [gate, h, Gate.parents] at hj
    · have hcode := Tableau.gateCode_wf tm (n := n) (T := T) (g := i.val - n) (by omega)
      have hparent : j ∈ (Tableau.gateCode tm n T (i.val - n)).2 := by
        simpa [gate, h, decodeCode_parents _ hcode.1] using hj
      have := hcode.2 j hparent
      omega

/-- The circuit's values are the numbered-wire values of the CSLib tableau. -/
theorem value_circuit (tm : MultiTapeTM k Bool State) (T : ℕ) (x : List Bool)
    (i : ℕ) (hi : i < wireCount k State x.length T) :
    (circuit tm x.length T).value (fun j => x[j.val]'j.isLt) i = Tableau.val tm T x i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    let j : Fin (circuit tm x.length T).n := ⟨i, hi⟩
    change (circuit tm x.length T).value (fun p => x[p.val]'p.isLt) j.val = _
    rw [Circuit.value_fin, Circuit.eval_eq]
    change Gate.eval (fun p => x[p.val]'p.isLt) ((circuit tm x.length T).value (fun p => x[p.val]'p.isLt))
      (gate tm x.length T i) = _
    by_cases hj : i < x.length
    · rw [Tableau.val_input tm hj]
      simp [gate, hj, Gate.eval]
    · have hg : i - x.length < Tableau.numGates k State T := by
        unfold wireCount at hi
        omega
      have hw : x.length + (i - x.length) = i := by omega
      have hcode := Tableau.gateCode_wf tm (n := x.length) (T := T) (g := i - x.length) hg
      have hval := Tableau.val_add tm (T := T) (x := x) hg
      rw [hw] at hval
      rw [gate, dite_eq_right hj, decodeCode_eval _ _ _ hcode.1, hval]
      congr 1
      funext a
      cases he : (Tableau.gateCode tm x.length T (i - x.length)).2[a.val]? with
      | none => rfl
      | some parent =>
        have hm : parent ∈ (Tableau.gateCode tm x.length T (i - x.length)).2 :=
          List.mem_of_getElem? he
        have hp : parent < i := hw ▸ hcode.2 _ hm
        exact ih parent hp (hp.trans hi)

/-- Address of the final output-tape symbol test at position j. -/
noncomputable def outputIndex (k : ℕ) (State : Type) [Fintype State] (n T j : ℕ)
    (s : Option Bool) : ℕ :=
  Tableau.wire (k := k + 1) (State := State) n T T
    (.col (.cell (Fin.last k) s) true 7) (T + j)

theorem outputIndex_lt (k : ℕ) (State : Type) [Fintype State] (n T j : ℕ)
    (hj : j ≤ T) (s : Option Bool) :
    outputIndex k State n T j s < wireCount (k + 1) State n T := by
  have hc : T + j < Tableau.numCols T := by unfold Tableau.numCols; omega
  have h := Tableau.Loc.offset_lt (k := k + 1) (State := State) (T := T)
    (l := .col (.cell (Fin.last k) s) true 7) (c := T + j) hc
  simp only [outputIndex, Tableau.wire, wireCount, Tableau.numGates, Nat.succ_mul]
  omega

/-- The bounded output-wire address. -/
noncomputable def outputWire (tm : MultiTapeTM k Bool State) (n T : ℕ)
    (j : Fin (T + 1)) (s : Option Bool) : Fin (circuit tm.outputToTape n T).n :=
  ⟨outputIndex k State n T j s, outputIndex_lt k State n T j (Nat.le_of_lt_succ j.isLt) s⟩

/-- The output tape is read up to the time bound, including its first blank. -/
theorem value_output (tm : MultiTapeTM k Bool State) (T : ℕ) (x : List Bool)
    (hx : x.length < 2 * T) (j : Fin (T + 1)) (s : Option Bool) :
    (circuit tm.outputToTape x.length T).eval (fun p => x[p.val]'p.isLt)
        (outputWire tm x.length T j s) =
      decide ((tm.runFrom (tm.initCfg x) T).output[j.val]? = s) := by
  rw [← Circuit.value_fin, value_circuit]
  · have hc : T + j.val < Tableau.numCols T := by
      have := j.isLt
      unfold Tableau.numCols
      omega
    change Tableau.val tm.outputToTape T x (outputIndex k State x.length T j s) = _
    rw [outputIndex, (Tableau.invariant_le tm.outputToTape hx T le_rfl).2 _ hc]
    simp only [Tableau.colSem, initCfg_outputToTape]
    rw [show tm.outputToTape.runFrom (outCfg (tm.initCfg x)) T =
        outCfg (tm.runFrom (tm.initCfg x) T) from
      runFrom_map (outCfgHom tm) (tm.initCfg x) T]
    rw [outCfg_workTapes_last, show ((T + j.val : ℕ) : ℤ) - (T : ℤ) = (j.val : ℤ) by omega,
      tapeOfList_ofNat]
  · exact (outputWire tm x.length T j s).isLt

/-- A fixed polynomial time budget, with padding for the input columns. -/
def timeBound (c d n : ℕ) : ℕ := c * (n + 1) ^ d + n + 1

theorem input_lt_timeBound (c d n : ℕ) : n < 2 * timeBound c d n := by
  unfold timeBound
  omega

/-- Choose a fixed finite machine and a polynomial deadline for a polynomial-time word
transducer. The deadline suffices for both the final output and the padded tableau. -/
theorem exists_machine {α β : Type} {f : α → β} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} (h : ComputableInPolyTime f encIn encOut) :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : MultiTapeTM k Bool State) (c d : ℕ),
      ∀ a, let x := encIn a
           (tm.runFrom (tm.initCfg x) (timeBound c d x.length)).output = encOut (f a) := by
  obtain ⟨t, s, ht, _, k, State, hState, tm, htm⟩ := h
  obtain ⟨c, d, hcd⟩ := Cslib.polynomiallyBounded_iff_le.mp ht
  refine ⟨k, State, hState, tm, c, d, fun a => ?_⟩
  obtain ⟨p, hp, hhalt, hout, htime, _⟩ :=
    computesInTimeAndSpace_iff_exists_runPath.mp (htm a)
  have he := runPath_last_eq_runFrom p
  rw [hp] at he
  change p.length ≤ t (encIn a).length at htime
  have hle : p.length ≤ timeBound c d (encIn a).length := by
    have := hcd (encIn a).length
    unfold timeBound
    omega
  change (tm.runFrom (tm.initCfg (encIn a)) (timeBound c d (encIn a).length)).output = _
  rw [runFrom_eq_of_halt tm _ hle (he ▸ hhalt), ← he, hout]

/-- The number of gates is quadratic in the time budget, plus the input wires. -/
theorem wireCount_le (k : ℕ) (State : Type) [Fintype State] :
    ∃ c, ∀ n T, wireCount k State n T ≤ n + c * (T + 1) ^ 2 := by
  refine ⟨2 * (Tableau.scanWidth k + Tableau.colWidth k) +
    Tableau.globWidth k State + Tableau.gfWidth State + 2, fun n T => Nat.add_le_add_left ?_ n⟩
  unfold Tableau.numGates Tableau.blockSize Tableau.colStart Tableau.gfStart Tableau.globStart
    Tableau.numCols
  nlinarith [Nat.zero_le (Tableau.scanWidth k), Nat.zero_le (Tableau.colWidth k),
    Nat.zero_le (Tableau.globWidth k State), Nat.zero_le (Tableau.gfWidth State),
    Nat.mul_le_mul_left (T + 1) (Nat.succ_pos T)]

omit [Fintype State] [DecidableEq State] in
/-- A computation writes at most one output symbol per step. -/
theorem output_length_le (tm : MultiTapeTM k Bool State) (T : ℕ) (x : List Bool) :
    (tm.runFrom (tm.initCfg x) T).output.length ≤ T := by
  simpa [MultiTapeNTM.initCfg, Cfg.init] using tm.length_output_runFrom_le (tm.initCfg x) T

section Space

open ComputableInSpace

variable {α : Type} {encIn : α ↪ List Bool} {B : α → ℕ}
variable {n T i j : α → ℕ}

/-- The clock is computed from the input length with the same space budget. -/
theorem timeBound_inSpace (c d : ℕ) (hn : ComputableInSpace n encIn encNat B) :
    ComputableInSpace (fun x => timeBound c d (n x)) encIn encNat B := by
  unfold timeBound
  exact budget_natAdd
    (budget_natAdd (budget_natMul (budget_const c) (budget_natPow (budget_natSucc hn) d)) hn)
    (budget_const 1)

/-- The wire count uses a constant number of arithmetic operations. -/
theorem wireCount_inSpace (k : ℕ) (State : Type) [Fintype State]
    (hn : ComputableInSpace n encIn encNat B) (hT : ComputableInSpace T encIn encNat B) :
    ComputableInSpace (fun x => wireCount k State (n x) (T x)) encIn encNat B := by
  unfold wireCount Tableau.numGates
  exact budget_natAdd hn <| budget_natAdd (budget_const 2) <|
    budget_natMul (budget_natSucc hT) (Tableau.blockSize_inSpace hT)

/-- A wire description is produced in the budget for the input length, clock and wire index. -/
theorem gateCode_inSpace (tm : MultiTapeTM k Bool State)
    (hn : ComputableInSpace n encIn encNat B) (hT : ComputableInSpace T encIn encNat B)
    (hi : ComputableInSpace i encIn encNat B) :
    ComputableInSpace (fun x => gateCode tm (n x) (T x) (i x)) encIn (encOption encGate) B := by
  exact (budget_ite (budget_natLt hi hn) (budget_const none)
    (budget_optionSome (Tableau.gateCode_inSpace tm hn hT (budget_natSub hi hn)))).of_enc_eq
    fun x => by
      by_cases h : i x < n x <;> simp [gateCode, h]

/-- A final output address is computed from the input length, clock and output position. -/
theorem outputIndex_inSpace (k : ℕ) (State : Type) [Fintype State] (s : Option Bool)
    (hn : ComputableInSpace n encIn encNat B) (hT : ComputableInSpace T encIn encNat B)
    (hj : ComputableInSpace j encIn encNat B) :
    ComputableInSpace (fun x => outputIndex k State (n x) (T x) (j x) s) encIn encNat B := by
  unfold outputIndex Tableau.wire Tableau.Loc.offset Tableau.colStart
  exact budget_natAdd
    (budget_natAdd (budget_natAdd hn (budget_const 2))
      (budget_natMul hT (Tableau.blockSize_inSpace hT)))
    (budget_natAdd (budget_natAdd (budget_natAdd (Tableau.gfStart_inSpace hT) (budget_const _))
      (budget_natMul (budget_natAdd hT hj) (budget_const _))) (budget_const _))

/-- The gate query uses space linear in the binary lengths of the input length and wire index.
The clock is fixed by the polynomial, and valid wire indices are polynomially bounded. -/
theorem gateCode_linear (tm : MultiTapeTM k Bool State) (c d : ℕ) :
    ComputableInSpace (fun p : ℕ × ℕ => gateCode tm p.1 (timeBound c d p.1) p.2)
      (encPair encNat encNat) (encOption encGate) (fun p => (encPair encNat encNat p).length) :=
  gateCode_inSpace tm (fst encNat encNat) (timeBound_inSpace c d (fst encNat encNat))
    (snd encNat encNat)

/-- The output query uses space linear in the binary lengths of the input length and the
output position. The tape symbol being tested is a fixed part of the query. -/
theorem outputIndex_linear (k : ℕ) (State : Type) [Fintype State]
    (c d : ℕ) (s : Option Bool) :
    ComputableInSpace (fun p : ℕ × ℕ => outputIndex k State p.1 (timeBound c d p.1) p.2 s)
      (encPair encNat encNat) encNat (fun p => (encPair encNat encNat p).length) :=
  outputIndex_inSpace k State s (fst encNat encNat) (timeBound_inSpace c d (fst encNat encNat))
    (snd encNat encNat)

end Space

end Networks.SeedTableau

#print axioms Networks.SeedTableau.exists_machine
#print axioms Networks.SeedTableau.value_output
#print axioms Networks.SeedTableau.gateCode_linear
#print axioms Networks.SeedTableau.outputIndex_linear
