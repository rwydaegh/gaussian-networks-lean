import Networks.MatrixCycle

/-! Local finite counter program, a scalar execution trace, and the stationary
matrix equations on one level. The same transition row is reused on every
visit to its state. -/

noncomputable section
namespace Networks.MatrixProgram

open Networks.MatrixClock Networks.MatrixSweep Networks.MatrixMachine.History
open scoped Matrix Matrix.Norms.Frobenius
variable {N n T : ℕ} {Q ι κ : Type*} {e : ℝ}

structure Control (Q ι κ : Type*) where
  init : Q
  initial : κ → ℝ
  test : Q → Option κ
  next : Q → Bool → Q
  output : Q → Bool → Op ι
  slope : Q → Bool → κ → ℝ
  offset : Q → Bool → κ → ℝ

/-- A true branch is the zero case. At a state without a test the two
branches may be assigned the same instruction. -/
structure Path (p : Control Q ι κ) (n T : ℕ) where
  state : ℕ → Q
  bit : ℕ → Bool
  value : κ → ℕ → ℝ
  length : 2^n ≤ (T : ℝ)
  init : state 0 = p.init
  initial : ∀ i, value i 0 = p.initial i
  correct : ∀ t < T - 1, ∀ i, p.test (state t) = some i →
    (bit t = true ↔ value i t = 0)
  gap : ∀ i t, t < T - 1 → p.test (state t) = some i →
    value i t = 0 ∨ increment T ≤ value i t
  step : ∀ t < T - 1, state (t+1) = p.next (state t) (bit t)
  update : ∀ i t, t < T - 1 → value i (t+1) =
    p.slope (state t) (bit t) i * value i t + p.offset (state t) (bit t) i
  bound : ∀ i t, t < T - 1 → |p.slope (state t) (bit t) i| ≤ if t < n then 2 else 1

structure Local (N : ℕ) (Q ι κ : Type*) where
  U : Mat N
  K : Mat N
  H : Mat N
  P : Q → Mat N
  C : κ → Mat N
  F : κ → Mat N
  B : κ → Mat N
  X : ι → Mat N
  Z : Mat N
  Y : Mat N

namespace Local
variable (m : Local N Q ι κ) (p : Control Q ι κ)

def guard (q : Q) (b : Bool) : Mat N :=
  match p.test q with
  | none => 1
  | some i => if b then m.F i else 1 - m.F i

def gate (q : Q) (b : Bool) : Mat N := (1 - m.H) * m.P q * m.guard p q b

def advance (X : Mat N) : Mat N := m.Uᵀ * X * m.U

def trace (w : Path p n T) : Trace N κ where
  startFlag := m.H
  startClock := m.K
  clock t := shift m.U m.K (t+1)
  flag t := shift m.U m.H (t+1)
  state t := shift m.U (m.P (w.state t)) (t+1)
  counter i t := shift m.U (m.C i) (t+1)
  zeroFlag i t := shift m.U (m.F i) (t+1)
  slack i t := shift m.U (m.B i) (t+1)
  test t := p.test (w.state t)
  value := w.value
  slope i t := p.slope (w.state t) (w.bit t) i
  offset i t := p.offset (w.state t) (w.bit t) i

structure Rows (T : ℕ) (e : ℝ) : Prop where
  nonneg : 0 ≤ e
  unitary : m.Uᵀ * m.U = 1
  contract : Contraction m.U
  counter : Contraction m.K
  flag_project : Capacity.Edge.IsProjection m.H
  state_project : ∀ q, Capacity.Edge.IsProjection (m.P q)
  zero_project : ∀ i, Capacity.Edge.IsProjection (m.F i)
  slack_pos : ∀ i, (m.B i).PosSemidef
  clock_flag : ‖(m.K - (1 - increment T) • (1 : Mat N)) * m.H‖ ≤ e
  clock_update : ‖m.advance m.K - m.K - increment T • (1 : Mat N) + m.H‖ ≤ e
  initial_state : ‖(1 - m.advance (m.P p.init)) * m.H‖ ≤ e
  next_state : ∀ q b, ‖(1 - m.advance (m.P (p.next q b))) * m.gate p q b‖ ≤ e
  counter_initial : ∀ i, ‖(m.advance (m.C i) - p.initial i • (1 : Mat N)) * m.H‖ ≤ e
  counter_update : ∀ i q b,
    ‖(m.advance (m.C i) - p.slope q b i • m.C i - p.offset q b i • (1 : Mat N)) *
      m.gate p q b‖ ≤ e
  zero_test : ∀ i, ‖m.C i * m.F i‖ ≤ e
  positive_test : ∀ i, ‖(m.C i - increment T • (1 : Mat N) - m.B i) * (1 - m.F i)‖ ≤ e
  counter_comm_flag : ∀ i, ‖m.C i * m.H - m.H * m.C i‖ ≤ e
  counter_comm_state : ∀ i q, ‖m.C i * m.P q - m.P q * m.C i‖ ≤ e
  counter_comm_zero : ∀ i j, ‖m.C i * m.F j - m.F j * m.C i‖ ≤ e
  clock_comm_flag : ‖m.K * m.H - m.H * m.K‖ ≤ e
  clock_comm_state : ∀ q, ‖m.K * m.P q - m.P q * m.K‖ ≤ e
  clock_comm_zero : ∀ j, ‖m.K * m.F j - m.F j * m.K‖ ≤ e

end Local
end Networks.MatrixProgram
