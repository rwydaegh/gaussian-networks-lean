import Networks.SeedTableau
import Networks.SeedSelector
import Networks.SeedRowsSyntax

/-! Attach the selector's final tape wires to the corresponding signed rows. The list
of candidates and all wire addresses depend only on the input length and the fixed machine. -/

namespace Networks.SeedTableau

open SeedCircuit SeedRows SeedSelector SeedSigns
open Turing Turing.MultiTapeTM

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]

/-- Row at a candidate address. Its output wire tests the corresponding selector bit. -/
noncomputable def candidateAt (tm : MultiTapeTM k Bool State) (m T B : ℕ)
    (hB : (candidates B).length ≤ T) (j : Fin (candidates B).length) :
    Candidate (circuit tm.outputToTape m T).n B :=
  let z := (candidates B).get j
  have hz : z.1 < B ∧ z.2.1 < B ∧ z.2.2.1 < B :=
    mem_candidates.mp (List.get_mem (candidates B) j)
  ⟨⟨z.1, hz.1⟩, ⟨z.2.1, hz.2.1⟩, ⟨z.2.2.1, hz.2.2⟩, z.2.2.2,
    outputWire tm m T (j.castLE (Nat.le_succ_of_le hB)) (some true)⟩

@[simp] theorem candidateAt_triple (tm : MultiTapeTM k Bool State) (m T B : ℕ)
    (hB : (candidates B).length ≤ T) (j : Fin (candidates B).length) :
    (candidateAt tm m T B hB j).triple = (candidates B).get j := rfl

@[simp] theorem candidateAt_out (tm : MultiTapeTM k Bool State) (m T B : ℕ)
    (hB : (candidates B).length ≤ T) (j : Fin (candidates B).length) :
    (candidateAt tm m T B hB j).out.val = outputIndex k State m T j.val (some true) := rfl

/-- All signed rows in selector order. -/
noncomputable def candidateRows (tm : MultiTapeTM k Bool State) (m T B : ℕ)
    (hB : (candidates B).length ≤ T) : List (Candidate (circuit tm.outputToTape m T).n B) :=
  (List.finRange _).map (candidateAt tm m T B hB)

@[simp] theorem length_candidateRows (tm : MultiTapeTM k Bool State) (m T B : ℕ)
    (hB : (candidates B).length ≤ T) :
    (candidateRows tm m T B hB).length = 2 * B ^ 3 := by
  simp [candidateRows, length_candidates]

private theorem value_output_ofFn (tm : MultiTapeTM k Bool State) {m : ℕ} (T : ℕ)
    (x : Fin m → Bool) (hm : m < 2 * T) (j : Fin (T + 1)) (s : Option Bool) :
    (circuit tm.outputToTape m T).eval x (outputWire tm m T j s) =
      decide ((tm.runFrom (tm.initCfg (List.ofFn x)) T).output[j.val]? = s) := by
  have h (word : List Bool) (hw : word.length = m) :
      (circuit tm.outputToTape m T).eval (fun p => word[p.val]'(hw.symm ▸ p.isLt))
        (outputWire tm m T j s) =
        decide ((tm.runFrom (tm.initCfg word) T).output[j.val]? = s) := by
    subst m
    exact value_output tm T word hm j s
  simpa using h (List.ofFn x) List.length_ofFn

/-- The selected triples are exactly the rows whose assigned output wire evaluates to true. -/
theorem mem_selected_iff_candidateRows (tm : MultiTapeTM k Bool State) {m T B : ℕ}
    (hB : (candidates B).length ≤ T) (x : Fin m → Bool) (hm : m < 2 * T)
    {bits : List Bool} (hRun : (tm.runFrom (tm.initCfg (List.ofFn x)) T).output = bits)
    (z : Triple) :
    z ∈ selected B bits ↔
      ∃ r ∈ candidateRows tm m T B hB, r.triple = z ∧
        (circuit tm.outputToTape m T).eval x r.out = true := by
  have hEval (j : Fin (candidates B).length) :
      (circuit tm.outputToTape m T).eval x (candidateAt tm m T B hB j).out = true ↔
        bits[j.val]? = some true := by
    change (circuit tm.outputToTape m T).eval x
      (outputWire tm m T (j.castLE (Nat.le_succ_of_le hB)) (some true)) = true ↔ _
    rw [value_output_ofFn tm T x hm, hRun]
    simp
  rw [mem_selected]
  constructor
  · rintro ⟨j, hj, hb⟩
    exact ⟨candidateAt tm m T B hB j, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩,
      hj, (hEval j).mpr hb⟩
  · rintro ⟨r, hr, hz, he⟩
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hr
    exact ⟨j, hz, (hEval j).mp he⟩

/-- A fixed machine computes the selector within a polynomial time budget that also bounds
the number of candidate addresses for every input length. -/
theorem exists_selectorMachine {emit : List Bool → List Bool} (b e : ℕ)
    (hPoly : ComputableInPolyTime emit encBits encBits)
    (hLen : ∀ word, (emit word).length = (candidates (bound b e word.length)).length) :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : MultiTapeTM k Bool State) (c d : ℕ),
      (∀ word : List Bool,
        (tm.runFrom (tm.initCfg word) (timeBound c d word.length)).output = emit word) ∧
      (∀ m, (candidates (bound b e m)).length ≤ timeBound c d m) := by
  obtain ⟨k, State, hState, tm, c, d, hRun⟩ := exists_machine hPoly
  change ∀ word : List Bool,
    (tm.runFrom (tm.initCfg word) (timeBound c d word.length)).output = emit word at hRun
  refine ⟨k, State, hState, tm, c, d, hRun, fun m => ?_⟩
  let word := List.replicate m false
  have hw : word.length = m := List.length_replicate
  have h := output_length_le tm (timeBound c d word.length) word
  rw [hRun, hLen, hw] at h
  exact h

end Networks.SeedTableau

#print axioms Networks.SeedTableau.mem_selected_iff_candidateRows
#print axioms Networks.SeedTableau.exists_selectorMachine
