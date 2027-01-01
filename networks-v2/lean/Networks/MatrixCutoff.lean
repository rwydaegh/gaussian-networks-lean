import Networks.MatrixWitness
import Networks.MatrixTapePackedLocal

/-! Join the local tapes to the branch and readout maps in their common
coordinate system. Every coordinate uses the same workspace and cutoff. -/
noncomputable section
namespace Networks.MatrixSample
open Matrix MatrixProgram MatrixPrinted MatrixLowerClock MatrixWitness MatrixCutoffGlobal
open scoped Matrix Kronecker
variable {d k N L : ℕ} {Q κ : Type} [Fintype Q] [Fintype κ]
variable {p : Fixed Q (Symbol d k) κ} {x : Fin d → ℕ → Bool}
variable {size : Fin (N+1) → ℕ} {a : ℕ → ℕ}

/-- Bits stored in the finite cyclic workspace, in chronological order. -/
def streamChunk (x : Fin d → ℕ → Bool) (k B : ℕ) (l : Fin B) (jr : Fin d × Fin k) : Bool :=
  x jr.1 (k*l.val+jr.2.val)

abbrev rowCount (d k : ℕ) (Q κ : Type) [Fintype Q] [Fintype κ] : ℝ :=
  Fintype.card (MatrixRank.Row d k Q (Symbol d k) κ)

set_option maxHeartbeats 1500000 in
theorem cutoff
    (r : ClockRankPlan d k x a N)
    (hs : ∀ n : Fin N, size n.castSucc = 2 * size n.succ)
    (hm : ∀ n : Fin (N+1), size n * Fintype.card (Tape.BitBasis d k (N+1)) = r.level n.val)
    (hk : 0 < k)
    (X : ∀ n : Fin (N+1), Tape.LocalLevel p L (streamChunk x k (N+1)) n.val n.isLt (size n)) :
    ∃ Y : Point r.ambient d k Q κ, 0 < r.ambient ∧ (ambient p L).Valid Y ∧
      (ambient p L).defect Y ≤ rowCount d k Q κ * r.h ∧
      ∀ j, (Y ((ambient p L).reward j)).trace = (r.root j : ℝ) := by
  let R := fun n => (X n).raw
  refine rank_finite_model hs r hm (assembled R) (Symbol.pins d k) p Symbol.types L hk
    (assembled_target R _ (fun n j t => (X n).digit j t)) ?_
    (assembled_valid R hs p Symbol.types L (fun n => (X n).kind))
    (row_sqNorm_le R hs p Symbol.types L r hm (fun n => (X n).controllerUnitary)
      (fun l h n => (X n).letterUnitary l h) ?_)
  · intro pin
    cases pin with
    | B j t => exact ⟨Tape.bitB (streamChunk x k (N+1)) j t,
        assembled_tensor R (.B j t) _ (fun n => (X n).pinB j t)⟩
    | C j t => exact ⟨Tape.bitC j t, assembled_tensor R (.C j t) _ (fun n => (X n).pinC j t)⟩
    | U => exact ⟨Tape.bitU d k (N+1), assembled_tensor R .U _ (fun n => (X n).pinU)⟩
  · intro n j
    have he : MatrixAssembly.Global.localValue R L (fun n => MatrixClock.dyadic n.val) n =
        MatrixAssembly.Global.localValue (fun _ : Unit => (X n).raw) L
          (fun _ => MatrixClock.dyadic n.val) () := by
      funext v
      cases v <;> rfl
    rw [he]
    exact (X n).residual j

theorem finite_of_levels (hk : 0 < k)
    (h : ∀ N (n : Fin (N+1)), ∃ b : ℕ, 0 < b ∧ ∀ m : ℕ, b ∣ m →
      Nonempty (Tape.LocalLevel p L (streamChunk x k (N+1)) n.val n.isLt m)) :
    FiniteWitnesses (ambient p L) k x
      (rowCount d k Q κ) := by
  intro N
  let P := fun (n : Fin (N+1)) m =>
    Nonempty (Tape.LocalLevel p L (streamChunk x k (N+1)) n.val n.isLt m)
  have hc : ∀ n, ∃ b : ℕ, 0 < b ∧ ∀ m : ℕ, 0 < m → b ∣ m → P n m := by
    intro n
    obtain ⟨b,hb,hb'⟩ := h N n
    exact ⟨b,hb,fun m _ => hb' m⟩
  obtain ⟨a,r,size,hs,hm,hX⟩ := simultaneous d k N x
    (Tape.BitBasis d k (N+1)) P hc
  exact ⟨a,r,cutoff r hs hm hk (fun n => Classical.choice (hX n))⟩

end Networks.MatrixSample
#print axioms Networks.MatrixSample.cutoff
#print axioms Networks.MatrixSample.finite_of_levels
