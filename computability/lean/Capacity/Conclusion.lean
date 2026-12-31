import Capacity.Reduction
import Capacity.Scale
import Capacity.Perturb

/-! The final reduction. The game input and the uniform analytic estimates
are explicit hypotheses, separate from the operational and computability
definitions. The same reduction works for every value between the Gaussian
and operational sums. -/
noncomputable section
namespace Capacity
open Nat.Partrec (Code)

/-- One promise for the entire input class, including the three fixed links. -/
structure PromiseClass where
  alphabet : Finset ℚ
  w : ℕ
  fixed : ∀ d : ℕ, Fin d → ℚ
  cross : ℚ

def PromiseClass.accepts (p : PromiseClass) : Input → Prop :=
  Family p.alphabet p.w p.fixed p.cross

/-- A partially recursive program need only terminate on promised inputs. -/
def Approximable (p : PromiseClass) (V : Channel → ℝ) (η : ℚ) : Prop :=
  ∃ f : Input →. QCode, Partrec f ∧ ∀ i, p.accepts i →
    ∃ q ∈ f i, |(q.val : ℝ) - V i.channel| ≤ (η : ℝ)

def UpperStream (p : PromiseClass) (V : Channel → ℝ) : Prop :=
  ∃ f : Input × ℕ →. QCode, Partrec f ∧
    ∀ i, p.accepts i → ∃ q : ℕ → QCode,
      (∀ n, q n ∈ f (i, n)) ∧ (∀ n, V i.channel ≤ ((q n).val : ℝ)) ∧
        ∀ ε : ℝ, 0 < ε → ∃ n, ((q n).val : ℝ) < V i.channel + ε

/-- Conditions still required at the input to the perturbation theorem.
Only the one-use matrices appear here. -/
structure Geometry {l : ℕ} (g : Data l) (C : ℝ) : Prop where
  levels : ∃ a : Fin (l*g.m) → ℚ, g.A = Matrix.diagonal a ∧
    (∀ i j, a i ≠ a j → 1 ≤ (a i - a j)^2) ∧
    (∀ i j, a i = a j → g.K i j = 0) ∧ g.perturbConstant a ≤ C
  comm : g.B = g.K * g.A - g.A * g.K
  skew : g.K.transpose = -g.K

theorem Geometry.bounds {l : ℕ} {g : Data l} {C : ℝ} (h : Geometry g C)
    (s : ℚ) (hs : 0 < s) (hs1 : (s:ℝ) ≤ 1) : g.Perturbation s C := by
  obtain ⟨a, ha, gap, zero, hc⟩ := h.levels
  exact g.perturbation s a ha gap h.comm h.skew zero hs.le (by exact_mod_cast hs1) hc

/-- The data supplied by the game and the matrix construction, independently
of the perturbation scale. The computability obligations use actual codes. -/
structure Construction (l : ℕ) (g : Code → Data l) (ξ Δ : ℚ) (C δ : ℝ) : Prop where
  dim : 0 < l
  xi : 0 < ξ
  gap : 0 < Δ
  constant : 0 ≤ C
  radius : 0 < δ
  game : ∀ c, (g c).Game c Δ
  geometry : ∀ c, Geometry (g c) C
  offset : ∃ a : Code → QCode, Computable a ∧ ∀ c, (a c).val = (g c).offset
  encoding : ∀ s : ℚ, 0 < s → (s:ℝ) < δ → (s:ℝ) ≤ 1 →
    Computable (fun c => ((g c).H s ξ).encode) ∧
      ∃ p : PromiseClass, ∀ c, p.accepts ((g c).H s ξ).encode

/-- Uniform in the Turing machine and in the number of uses. -/
def Estimates {l : ℕ} (g : Code → Data l) (ξ : ℚ) (C δ : ℝ) : Prop :=
  ∀ s : ℚ, 0 < s → (s:ℝ) < δ → (s:ℝ) ≤ 1 → ∀ c, (g c).Entropy s ξ C

def Between (V : Channel → ℝ) : Prop :=
  ∀ H : Channel, 0 < H.d → H.gaussian ≤ V H ∧ V H ≤ H.capacity

variable {l : ℕ} {g : Code → Data l} {ξ Δ : ℚ} {C δ : ℝ}

/-- The scale, channel family and error are fixed before the choice of V. -/
theorem reduction (build : Construction l g ξ Δ C δ) (entropy : Estimates g ξ C δ) :
    ∃ (p : PromiseClass) (η : ℚ) (x : Code → Input), 0 < η ∧
      ∀ V, Between V → ∃ r, HaltingGap (fun i => V i.channel) p.accepts x r η := by
  obtain ⟨s, hs, hsδ, hs1, hE⟩ := exists_scale l ξ Δ C δ
    build.dim build.xi build.gap build.constant build.radius
  obtain ⟨hx, p, hp⟩ := build.encoding s hs hsδ hs1
  obtain ⟨a, ha, hval⟩ := build.offset
  have hα : 0 < Data.alpha l s ξ := by
    have := build.dim
    have := build.xi
    unfold Data.alpha
    positivity
  have hΔ := build.gap
  refine ⟨p, Data.alpha l s ξ * Δ / 8, fun c => ((g c).H s ξ).encode,
    by positivity, ?_⟩
  intro V hV
  have hd (c : Code) : 0 < ((g c).H s ξ).d := Nat.mul_pos build.dim (g c).positive
  have bound (c : Code) := (build.geometry c).bounds s hs hs1
  have est := entropy s hs hsδ hs1
  refine comparison_gap (a := a) (E := Data.err s ξ C) hx hp ha hα hΔ hE ?_ ?_
  · intro c hc
    rw [hval, Input.channel_encode]
    exact (Data.lower build.dim (build.game c) (bound c) (est c) hc).trans
      (hV _ (hd c)).1
  · intro c hc
    rw [hval, Input.channel_encode]
    exact (hV _ (hd c)).2.trans
      (Data.upper build.dim (build.game c) (bound c) (est c) hc)

/-- The two conclusions of the paper subject to the indicated hypotheses. -/
theorem obstruction (build : Construction l g ξ Δ C δ) (entropy : Estimates g ξ C δ)
    (coding : ∀ H : Channel, 0 < H.d → H.gaussian ≤ H.capacity) :
    ∃ (p : PromiseClass) (η : ℚ), 0 < η ∧
      ¬ Approximable p Channel.capacity η ∧ ¬ Approximable p Channel.gaussian η ∧
      ¬ UpperStream p Channel.capacity ∧ ¬ UpperStream p Channel.gaussian := by
  obtain ⟨p, η, x, hη, gap⟩ := reduction build entropy
  obtain ⟨_, hc⟩ := gap Channel.capacity (fun H hd => ⟨coding H hd, le_rfl⟩)
  obtain ⟨_, hg⟩ := gap Channel.gaussian (fun H hd => ⟨le_rfl, coding H hd⟩)
  exact ⟨p, η, hη, hc.no_approximation, hg.no_approximation,
    hc.no_upper_enumeration, hg.no_upper_enumeration⟩

end Capacity
