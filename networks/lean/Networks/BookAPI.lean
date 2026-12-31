import Networks.Lower

/-!
# Local physical codes for the parity relay

The digital books are shared by all consumers of each broadcast. The
decoder at U stores the side information from one block and removes the
next block's simultaneous broadcasts before decoding its core index.
-/

noncomputable section

namespace Networks.Parity

open MeasureTheory ProbabilityTheory Letters.Channel PayloadCell
open scoped Classical

variable {m k n l u : ℕ} {r : Fin k → ℕ} {R δ : ℝ}

abbrev First (l : ℕ) (r : Fin k → ℕ) (i : Fin k) := PayloadBits (r i) × PayloadBits (l - r i)
abbrev Second (l : ℕ) (r : Fin k → ℕ) (i : Fin k) := PayloadBits (l - r i) × PayloadBits (r i)

structure Tx (α : Type) (n : ℕ) where
  send : α → Space n
  peak : ∀ x, ‖send x‖^2 ≤ (n : ℝ)

structure Rx (α : Type) [MeasurableSpace α] (n : ℕ) where
  read : Space n → α
  meas : Measurable read

variable (H : ScalarIC (Fin k)) (A : Gains m (Fin k))

/-- Digital transmitters and the corresponding scalar receiver guarantees.
All incoming signals include the one physical observation noise. -/
structure DigitalBooks (A : Gains m (Fin k)) (n l : ℕ) (r : Fin k → ℕ) (u : ℕ) (R : ℝ) where
  src : Tx (PayloadMessage m k l r u) n
  aBook : (i : Fin k) → Tx (First l r i) n
  bBook : (i : Fin k) → Tx (Second l r i) n
  jBook : Tx (PayloadParity k l r) n
  dBook : (i : Fin k) → Tx (First l r i) n
  fBook : (i : Fin k) → Tx (Second l r i) n
  zBook : Tx (PayloadBits u) n
  root : Rx (PayloadMessage m k l r u) n
  toE : Fin m → (i : Fin k) → Rx (First l r i) n
  pair : Fin m → (i : Fin k) → Rx (First l r i × Second l r i) n
  store : (a : Fin m) → (i : Fin k) →
    Rx (PayloadParity k l r × ({b : Fin m // b ≠ a} → Second l r i)) n
  peel : Fin m → Fin k → Rx (Space n) n
  sink : Rx (PayloadMessage m k l r u) n
  root_ok : ∀ x z, ‖z‖ ≤ R * Real.sqrt n → root.read ((A.source : ℝ) • src.send x + z) = x
  e_ok : ∀ a i x z, ‖z‖ ≤ R * Real.sqrt n →
    (toE a i).read ((A.AtoE a i : ℝ) • (aBook i).send x + z) = x
  pair_ok : ∀ a i x y z, ‖z‖ ≤ R * Real.sqrt n →
    (pair a i).read ((A.AtoHL a i : ℝ) • (aBook i).send x +
      (A.BtoHL a i : ℝ) • (bBook i).send y + z) = (x,y)
  store_ok : ∀ a i (x : PayloadParity k l r) (y : Fin m → Second l r i)
      (tx : Node m (Fin k) → Space n) z,
    tx .J = jBook.send x → (∀ b, tx (.B b i) = (bBook i).send (y b)) →
    ‖z‖ ≤ coreRadius H i R * Real.sqrt n →
    (store a i).read (side A tx a i + z) = (x, fun b => y b.val)
  peel_ok : ∀ a i (tx : Node m (Fin k) → Space n) z,
    (tx .J = 0 ∨ ∃ x, tx .J = jBook.send x) →
    (∀ b, tx (.B b i) = 0 ∨ ∃ y, tx (.B b i) = (bBook i).send y) →
    ‖z‖ ≤ coreRadius H i R * Real.sqrt n → (peel a i).read (side A tx a i + z) = z
  sink_ok : ∀ (x : PayloadMessage m k l r u) (tx : Node m (Fin k) → Space n) z,
    tx .Z = zBook.send x.2 →
    (∀ a i, tx (.D a i) = (dBook i).send (coherent (gateA (x.1 a i)) (gateB (x.1 a i)))) →
    (∀ a i, tx (.F a i) = (fBook i).send (bypass (gateA (x.1 a i)) (gateB (x.1 a i)))) →
    ‖z‖ ≤ R * Real.sqrt n → sink.read (mix tx (sinkGain A) + z) = x

end Networks.Parity
