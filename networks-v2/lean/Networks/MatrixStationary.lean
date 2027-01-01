import Networks.MatrixController
import Networks.MatrixTranslate

/-! Stationary word and accumulator equations. Each branch has one fixed
output instruction, so their number does not depend on clock length. -/

noncomputable section
namespace Networks.MatrixProgram

open Networks.MatrixClock Networks.MatrixPrintWords Networks.MatrixSweep
variable {N n T : ℕ} {Q ι κ : Type*} {e : ℝ} {p : Control Q ι κ}
open scoped Matrix Matrix.Norms.Frobenius

def Path.script (w : Path p n T) (t : ℕ) : Op ι := p.output (w.state t) (w.bit t)

namespace Local

/-- All constraints below are on the original letters. The time T occurs
only through its reciprocal, the current clock increment. -/
structure OutputRows (m : Local N Q ι κ) (p : Control Q ι κ) (T : ℕ) (e : ℝ) : Prop
    extends m.Rows p T e where
  letter : ∀ i, Contraction (m.X i)
  comm : ∀ i, ‖m.X i * m.U - m.U * m.X i‖ ≤ e
  zc : Contraction m.Z
  yc : Contraction m.Y
  resetZ : ‖(m.advance m.Z - 1) * m.H‖ ≤ e
  resetY : ‖m.advance m.Y * m.H‖ ≤ e
  writeZ : ∀ q b, ‖(m.advance m.Z - (p.output q b).restart • (1 : Mat N) -
    (p.output q b).factor m.X * m.Z) * m.gate p q b‖ ≤ e
  writeY : ∀ q b, ‖(m.advance m.Y - (p.output q b).keep • m.Y -
    (p.output q b).addend T • m.Z) * m.gate p q b‖ ≤ e
  test : ∀ q b, p.output q b = .clear → ‖m.Y * m.gate p q b‖ ≤ e

variable {m : Local N Q ι κ}

/-- Apply the clock shift to the stationary output equations. -/
def toLevel (h : m.OutputRows p T e) (w : Path p n T)
    (htrace : (m.trace p w).Rows n T e)
    (hgate : ∀ t < T-1, shift m.U (m.gate p (w.state t) (w.bit t)) (t+1) =
      (m.trace p w).transition t) : Level N n T ι κ e where
  trace := m.trace p w
  rows := htrace
  op := w.script
  X := m.X
  U := m.U
  Z := m.Z
  Y := m.Y
  unitary := h.unitary
  contract := h.contract
  counter := h.counter
  clock0 := rfl
  letter := h.letter
  comm := h.comm
  zc := h.zc
  yc := h.yc
  resetZ := h.resetZ
  resetY := h.resetY
  writeZ t ht := by
    have hr := shift_residual h.unitary (t+1) (h.writeZ (w.state t) (w.bit t))
    rw [shift_mul h.unitary, hgate t ht, shift_sub h.unitary, shift_sub h.unitary,
      advance, shift_next h.unitary, shift_smul h.unitary, shift_one h.unitary,
      shift_mul h.unitary] at hr
    exact hr
  writeY t ht := by
    have hr := shift_residual h.unitary (t+1) (h.writeY (w.state t) (w.bit t))
    rw [shift_mul h.unitary, hgate t ht, shift_sub h.unitary, shift_sub h.unitary,
      advance, shift_next h.unitary, shift_smul h.unitary, shift_smul h.unitary] at hr
    exact hr
  test t ht htest := by
    have hr := shift_residual h.unitary (t+1) (h.test (w.state t) (w.bit t) htest)
    rw [shift_mul h.unitary, hgate t ht] at hr
    exact hr

end Local
end Networks.MatrixProgram
