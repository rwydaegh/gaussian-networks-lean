import NativeRevisionOperatorQuadratic
import NativeHaltingDecisionCore
import CslibFrontier.Computability.Machines.Turing.TM2.PartrecToTM2

namespace Networks.SeedCompiler

open Turing.MultiTapeTM
open HaltingLCS.NativeHaltingLCSSpecification (halts re_halts_poly)
open HaltingLCS.NativeRevisionOperator (OperatorPromise quadratic_operators_polytime)
open HaltingLCS.NativeRowEmitter (tableEncoding)
open HaltingLCS.NativeRowSyntax (Table baseArray)
open HaltingLCS.NativeTableInterpreterCodec (pack pack_polytime unpack unpack_pack)

private theorem unpack_computable : Computable unpack := by
  have hBits := Turing.PartrecToTM2.primrec_bits
  have hLength := Primrec.list_length.comp hBits
  exact (Primrec.list_take.comp (Primrec.pred.comp hLength) hBits).to_comp

/-- A fixed recognizer for a binary language gives a polynomial-time row
emitter with the uniform finite-dimensional reflection gap. -/
theorem exists_emitter {W : List Bool → Prop} (hW : REPred W) :
    ∃ emit : List Bool → Table,
      ComputableInPolyTime emit encBits tableEncoding ∧
      ∃ gap : ℝ, 0 < gap ∧ ∀ word,
        OperatorPromise (baseArray (emit word)) gap (W word) := by
  have hPacked : REPred (fun n => W (unpack n)) := Partrec.comp hW unpack_computable
  obtain ⟨reduce, hReduce, hRecognizes⟩ := re_halts_poly hPacked
  obtain ⟨emit, hEmit, gap, hGap, hPromise⟩ := quadratic_operators_polytime
  refine ⟨emit ∘ reduce ∘ pack, hEmit.comp (hReduce.comp pack_polytime), gap, hGap, ?_⟩
  intro word
  change OperatorPromise (baseArray (emit (reduce (pack word)))) gap (W word)
  have hWord : halts (reduce (pack word)) ↔ W word := by
    simpa only [unpack_pack] using hRecognizes (pack word)
  rw [← propext hWord]
  exact hPromise (reduce (pack word))

end Networks.SeedCompiler
