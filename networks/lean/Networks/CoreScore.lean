import Networks.CoreKL
import Networks.Expansion
import Networks.Readout

/-!
Scalar pairs on a graph. The input from the Gaussian comparison concerns
only finite joint word laws. It pays a fixed coefficient per edge overlap.
A separate projection estimate controls the reward on the original graph.
The rational channel has unit powers, independent white noises and a finite
index set of individual transmitters and receivers.
-/

noncomputable section

namespace Networks.CoreScore

open MeasureTheory Letters.Channel Expansion Expansion.Projection
open scoped ENNReal Classical

/-- Rational input scaling in one pair. Before noise normalization the
two budgets are r·s² and t², where r is the first receiver's noise variance. -/
structure Split where
  s : ℚ
  t : ℚ
  pos_s : 0 < s
  pos_t : 0 < t
  circle : s ^ 2 + t ^ 2 = 1

def Split.a (p : Split) : ℚ := p.s ^ 2

theorem Split.pos (p : Split) : 0 < (p.a : ℝ) := by
  have hp := p.pos_s
  exact_mod_cast (show 0 < p.a from pow_pos hp 2)

theorem Split.lt_one (p : Split) : (p.a : ℝ) < 1 := by
  have hp := pow_pos p.pos_t 2
  exact_mod_cast (show p.s ^ 2 < 1 by linarith only [hp, p.circle])

def slope (p : Split) (x : ℝ) := deriv (W p.a) x

theorem exists_split {x δ ε : ℝ} (hx : 0 < x) (hx1 : x < 1) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ p : Split, x < (p.a : ℝ) ∧ (p.a : ℝ) < x + δ ∧
      0 < slope p x ∧ slope p x < ε := by
  obtain ⟨a, s, t, hs, ht, rfl, hab, h1, _, h2, h3, h4⟩ :=
    W_exists_rational_square_calibration hx hx1 hε hδ
  exact ⟨⟨s,t,hs,ht,by linarith only [hab]⟩, h1,h2,h3,h4⟩

/-- The two log terms are in twice the ordinary rate units. -/
def rate (p : Split) (x : ℝ) : Bool → ℝ
  | false => x * Real.log (1 + p.a / x) / 2
  | true => (1-x) * Real.log (1 + (1 - (p.a : ℝ)) / (1-x)) / 2

theorem rate_sum (p : Split) (x : ℝ) : (∑ i, rate p x i) = W p.a x / 2 := by
  rw [Fintype.sum_bool, rate, rate, add_comm, ← add_div]
  rfl

private theorem rate_tangent {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    x * Real.log (1 + a / x) ≤ x * Real.log 2 + (a - x) / 2 := by
  have h : 0 < 1 + a / x := by positivity
  have hlog := Real.log_le_sub_one_of_pos
    (div_pos h (by norm_num : (0 : ℝ) < 2))
  rw [Real.log_div h.ne' (by norm_num : (2 : ℝ) ≠ 0)] at hlog
  have hlin := mul_le_mul_of_nonneg_left hlog hx.le
  have he : x * ((1 + a / x) / 2 - 1) = (a - x) / 2 := by field_simp; ring
  rw [he] at hlin
  linarith only [hlin]

theorem rate_bounds (p : Split) {x : ℝ} (hx : 0 < x) (hx1 : x < 1) (i : Bool) :
    0 < rate p x i ∧ rate p x i < Real.log 2 / 2 := by
  have ha := p.pos
  have hb := sub_pos.mpr p.lt_one
  have hy := sub_pos.mpr hx1
  have hp : 0 < rate p x false := by
    exact half_pos (mul_pos hx (Real.log_pos (lt_add_of_pos_right _ (div_pos ha hx))))
  have hq : 0 < rate p x true := by
    exact half_pos (mul_pos hy (Real.log_pos (lt_add_of_pos_right _ (div_pos hb hy))))
  have hsum : rate p x false + rate p x true ≤ Real.log 2 / 2 := by
    rw [rate,rate]
    linarith only [rate_tangent hx ha, rate_tangent hy hb]
  cases i
  · exact ⟨hp, by linarith only [hsum,hq]⟩
  · exact ⟨hq, by linarith only [hsum,hp]⟩

/-- The active-direction optima plus the two restored energy prices.
Here x is the target rank fraction and y is the actual rank fraction. -/
def pair (p : Split) (x y : ℝ) : ℝ :=
  let c := (p.a : ℝ) / x
  let z := (1 - (p.a : ℝ)) / (1 - x)
  y * phi c + (1 - y) * phi z + p.a / (1 + c) + (1 - (p.a : ℝ)) / (1 + z)

theorem pair_eq (p : Split) {x : ℝ} (hx : 0 < x) (hx1 : x < 1) (y : ℝ) :
    pair p x y = W p.a x + slope p x * (y - x) := by
  have ha := p.pos
  have hb := sub_pos.mpr p.lt_one
  have hy := sub_pos.mpr hx1
  have he (r a : ℝ) (hr : 0 < r) : r * phi (a/r) + a / (1+a/r) =
      r * Real.log (1+a/r) := by
    rw [phi, mul_sub, ← mul_div_assoc, mul_div_cancel₀ _ hr.ne', sub_add_cancel]
  rw [slope, (W_hasDerivAt p.pos p.lt_one hx hx1).deriv]
  dsimp only [W,pair]
  linarith only [he x p.a hx, he (1-x) (1-p.a) hy]

/-- Every clique has one slot for each anchor. An edge (i,j) points from
i to j. A readout is supported both on its anchor and on its answer. -/
structure Layout (I J T : Type) [Fintype J] [Fintype T] [LinearOrder T] where
  p : J × T → I
  covers : Function.Surjective p
  injective : ∀ j, Function.Injective fun t => p (j,t)
  edges : Finset (Edge (I ⊕ T))
  loopless : ∀ v, (v,v) ∉ edges
  cliques : ∀ j, cliqueEdges p T j ⊆ edges
  anchor : J
  question : T → J
  answer : T → T
  atAnchor : ∀ t, Attached p edges t anchor t
  atAnswer : ∀ t, Attached p edges t (question t) (answer t)

/-- Square roots of r, t and ξ respectively in the unscaled comparison. -/
structure Links where
  noise : ℚ
  weak : ℚ
  edge : ℚ
  noise_pos : 0 < noise
  weak_pos : 0 < weak
  edge_pos : 0 < edge

abbrev Vertex (J T : Type) := (J × T) ⊕ T
abbrev Sender (J T : Type) [Fintype J] [Fintype T] := Fin (Fintype.card (Vertex J T × Bool))

variable {I J T : Type} [Fintype J] [Fintype T] [LinearOrder T]
  (G : Layout I J T)

def split (a b : Split) : Vertex J T → Split := Sum.elim (fun _ => a) (fun _ => b)

/-- White-noise scalar coefficients. False denotes the first user of a
pair. Incoming edges only run from a first user to another first user. -/
def coefficient (l : Links) (a b : Split) (i j : Vertex J T × Bool) : ℚ :=
  let q := split a b j.1
  match i.2, j.2 with
  | false, false =>
    if i.1 = j.1 then q.s
    else if (j.1, i.1) ∈ Expansion.edges G.p G.edges then l.weak * l.edge * q.s else 0
  | false, true => if i.1 = j.1 then l.weak * q.t / l.noise else 0
  | true, false => if i.1 = j.1 then l.noise * q.s else 0
  | true, true => if i.1 = j.1 then q.t else 0

def channel (l : Links) (a b : Split) : ScalarIC (Sender J T) :=
  let e := (Fintype.equivFin (Vertex J T × Bool)).symm
  ScalarIC.unit fun i j => coefficient G l a b (e i) (e j)

/-- The expected rates for every independent-message user, in nats. -/
def target (u : ℝ) (a b : Split) (i : Sender J T) : ℝ :=
  let v := (Fintype.equivFin (Vertex J T × Bool)).symm i
  match v.1 with
  | .inl _ => rate a (1 / (Fintype.card T : ℝ)) v.2
  | .inr _ => rate b (u / (Fintype.card T : ℝ)) v.2

def value (m N : ℕ) (u : ℝ) (a b : Split) :=
  ((m : ℝ) * (N : ℝ) * W a.a (1 / (N : ℝ)) + (N : ℝ) * W b.a (u / (N : ℝ))) / 2

omit [LinearOrder T] in
theorem target_sum (u : ℝ) (a b : Split) :
    (∑ i : Sender J T, target u a b i) = value (Fintype.card J) (Fintype.card T) u a b := by
  rw [← Equiv.sum_comp (Fintype.equivFin (Vertex J T × Bool))
    (target (J := J) (T := T) u a b), Fintype.sum_prod_type, Fintype.sum_sum_type]
  simp only [target, Equiv.symm_apply_apply, rate_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul, value]
  ring

private theorem ranks {N : ℕ} (hN : 1 < N) {u : ℝ} (hu : 0 < u) (hu1 : u < 1) :
    (0 < 1/(N : ℝ) ∧ 1/(N : ℝ) < 1) ∧ (0 < u/N ∧ u/N < 1) := by
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  have hnp := zero_lt_one.trans hn
  exact ⟨⟨one_div_pos.mpr hnp, (div_lt_one hnp).mpr hn⟩,
    ⟨div_pos hu hnp, (div_lt_one hnp).mpr (hu1.trans hn)⟩⟩

omit [LinearOrder T] in
theorem target_bounds (hN : 1 < Fintype.card T) {u : ℝ} (hu : 0 < u) (hu1 : u < 1)
    (a b : Split) (i : Sender J T) :
    0 < target u a b i ∧ target u a b i < Real.log 2 / 2 := by
  obtain ⟨⟨hx,hx1⟩,⟨hy,hy1⟩⟩ := ranks hN hu hu1
  unfold target
  dsimp only
  split
  · exact rate_bounds a hx hx1 _
  · exact rate_bounds b hy hy1 _

/-- Only a local estimate on the unexpanded graph. No equality of anchor
ranks is required away from exact witnesses. -/
def AnchorBound (u K : ℝ) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (Y : I ⊕ T → Assignment (Fin n)) (t : T),
    overlap (Y (.inl (G.p (G.question t, G.answer t)))) (Y (.inl (G.p (G.anchor,t)))) ≤
      u * rank (Y (.inl (G.p (G.anchor,t)))) + K * residual G.p G.edges Y

/-- Upper bound for the unweighted doubled score per use, including the
restored power costs. The projection index is time in the actual word. -/
def reward {n : ℕ} (u κ : ℝ) (a b : Split) (X : Vertex J T → Assignment (Fin n)) :=
  (∑ c : J × T, pair a (1 / (Fintype.card T : ℝ)) (rank (X (.inl c)))) +
  (∑ t : T, pair b (u / (Fintype.card T : ℝ)) (rank (X (.inr t)))) -
  κ * loss (Expansion.edges G.p G.edges) overlap X

/-- The open analytic comparison. It is local to the expanded graph,
with no hypothesis on clique ranks, the register, or its readout bound.
A posterior mixture can use the best of its finitely many projections. -/
def ProjectionComparison (l : Links) (u κ K : ℝ) (a b : Split) : Prop :=
  let H := channel G l a b
  ∀ (n : ℕ), 0 < n → ∀ (ν : Measure (Sender J T → Space n)) [IsProbabilityMeasure ν],
    (∃ s : Set (Sender J T → Space n), s.Finite ∧ ∀ᵐ w ∂ν, w ∈ s) →
    H.average ν (fun _ => id) → ScalarIC.totalCorrelation ν ≠ ∞ →
    ∃ X : Vertex J T → Assignment (Fin n),
      ∑ i, H.score ν i ≤ (n : ℝ) * (reward G u κ a b X / 2) +
        K * (ScalarIC.totalCorrelation ν).toReal

/-- The order of choices matters. The loss coefficient κ and admissible
window δ are fixed before the two rational splits are calibrated. -/
def ComparisonWindow (u : ℝ) : Prop :=
  ∃ (l : Links) (κ δ : ℝ), 0 < κ ∧ 0 < δ ∧
    ∀ a b : Split, 1 / (Fintype.card T : ℝ) < a.a →
      (a.a : ℝ) < 1 / (Fintype.card T : ℝ) + δ →
      u / (Fintype.card T : ℝ) < b.a → (b.a : ℝ) < u / (Fintype.card T : ℝ) + δ →
      ∃ K : ℝ, 0 ≤ K ∧ ProjectionComparison G l u κ K a b

private theorem sum_pair {A : Type} [Fintype A] (p : Split) {x : ℝ} (hx : 0 < x)
    (hx1 : x < 1) (r : A → ℝ) :
    (∑ i, pair p x (r i)) = Fintype.card A * W p.a x +
      slope p x * ((∑ i, r i) - Fintype.card A * x) := by
  simp only [pair_eq p hx hx1, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_sub_distrib]

/-- Evaluation of the affine rank terms. The two constant rank sums are
the number of designated cliques and the total readout u. -/
theorem reward_eq {n : ℕ} (hN : 1 < Fintype.card T) {u : ℝ} (hu : 0 < u) (hu1 : u < 1)
    (κ : ℝ) (a b : Split) (X : Vertex J T → Assignment (Fin n)) :
    reward G u κ a b X =
      2 * value (Fintype.card J) (Fintype.card T) u a b +
      (slope a (1 / (Fintype.card T : ℝ)) * (coreRank rank X - Fintype.card J) +
        slope b (u / (Fintype.card T : ℝ)) * (readout rank X - u) -
        κ * loss (Expansion.edges G.p G.edges) overlap X) := by
  obtain ⟨⟨hx,hx1⟩,⟨hy,hy1⟩⟩ := ranks hN hu hu1
  have hn : (Fintype.card T : ℝ) ≠ 0 := by exact_mod_cast (show Fintype.card T ≠ 0 by omega)
  rw [reward, sum_pair a hx hx1, sum_pair b hy hy1, Fintype.card_prod, Nat.cast_mul,
    mul_assoc (Fintype.card J : ℝ) _ (1 / _), mul_one_div, div_self hn, mul_one,
    mul_div_cancel₀ _ hn]
  unfold value coreRank readout
  ring

def budget (N : ℕ) (u K : ℝ) := 2 * u + (N : ℝ) * (K + (10 * (N : ℝ)^2 + 10))

theorem reward_le {n : ℕ} (hn : 0 < n) (hN : 1 < Fintype.card T) {u κ K : ℝ}
    (hu : 0 < u) (hu1 : u < 1) (hg : AnchorBound G u K)
    {a b : Split} (ha : 0 ≤ slope a (1 / (Fintype.card T : ℝ)))
    (hb : 0 ≤ slope b (u / (Fintype.card T : ℝ)))
    (hpay : budget (Fintype.card T) u K * slope b (u / (Fintype.card T : ℝ)) ≤
      slope a (1 / (Fintype.card T : ℝ)))
    (hprice : (1 + 2 * (Fintype.card J : ℝ)) * slope a (1 / (Fintype.card T : ℝ)) ≤ κ)
    (X : Vertex J T → Assignment (Fin n)) :
    reward G u κ a b X / 2 ≤ value (Fintype.card J) (Fintype.card T) u a b := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have h := pressure_of_anchor_overlaps G.covers G.injective G.edges G.cliques
    G.anchor G.question G.answer G.atAnchor G.atAnswer hu.le (hg n hn) ha hb hpay hprice X
  rw [reward_eq G hN hu hu1]
  exact (div_le_iff₀' (by norm_num : (0 : ℝ) < 2)).mpr (add_le_of_nonpos_right h)

theorem price_of_comparison (hN : 1 < Fintype.card T) {u κ K L : ℝ}
    (hu : 0 < u) (hu1 : u < 1) (hg : AnchorBound G u K)
    {l : Links} {a b : Split} (ha : 0 ≤ slope a (1 / (Fintype.card T : ℝ)))
    (hb : 0 ≤ slope b (u / (Fintype.card T : ℝ)))
    (hpay : budget (Fintype.card T) u K * slope b (u / (Fintype.card T : ℝ)) ≤
      slope a (1 / (Fintype.card T : ℝ)))
    (hprice : (1 + 2 * (Fintype.card J : ℝ)) * slope a (1 / (Fintype.card T : ℝ)) ≤ κ)
    (hL : 0 ≤ L) (hc : ProjectionComparison G l u κ L a b) :
    (channel G l a b).DependencePrice (∑ i : Sender J T, target u a b i)
      (L + Fintype.card (Sender J T)) := by
  apply ScalarIC.EntropyPrice.dependencePrice
  apply ScalarIC.FiniteEntropyPrice.entropyPrice
  refine ⟨Finset.sum_nonneg (fun i _ => (target_bounds hN hu hu1 a b i).1.le), hL, ?_⟩
  intro n hn ν _ hs hp ht
  obtain ⟨X,hX⟩ := hc n hn ν hs hp ht
  rw [target_sum]
  exact hX.trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (reward_le G hn hN hu hu1 hg ha hb hpay hprice X) (Nat.cast_nonneg _)) _)

/-- The resulting scalar core and the parts of its interface which do
not require a coding theorem. -/
structure Calibrated (u : ℝ) where
  l : Links
  a : Split
  b : Split
  K : ℝ
  old : 1 / (Fintype.card T : ℝ) < a.a
  read : u / (Fintype.card T : ℝ) < b.a
  price : (channel G l a b).DependencePrice (∑ i : Sender J T, target u a b i) K

/-- Rational powers enter the channel only through the two rational
square roots. The upper bound on the readout slope can depend on u. -/
theorem exists_calibration (hN : 1 < Fintype.card T) {u K : ℝ} (hu : 0 < u)
    (hu1 : u < 1) (hK : 0 ≤ K) (hg : AnchorBound G u K) (hw : ComparisonWindow G u) :
    Nonempty (Calibrated G u) := by
  obtain ⟨l,κ,δ,hκ,hδ,hcomp⟩ := hw
  obtain ⟨⟨hx,hx1⟩,⟨hy,hy1⟩⟩ := ranks hN hu hu1
  have hm : 0 < 1 + 2 * (Fintype.card J : ℝ) := by positivity
  obtain ⟨a,ha,ha',hη,hη'⟩ := exists_split hx hx1 hδ (div_pos hκ hm)
  have hB : 0 < budget (Fintype.card T) u K := by unfold budget; positivity
  obtain ⟨b,hb,hb',hσ,hσ'⟩ := exists_split hy hy1 hδ (div_pos hη hB)
  obtain ⟨L,hL,hc⟩ := hcomp a b ha ha' hb hb'
  exact ⟨⟨l,a,b,L + Fintype.card (Sender J T),ha,hb,price_of_comparison G hN hu hu1 hg
    hη.le hσ.le ((lt_div_iff₀' hB).mp hσ').le ((lt_div_iff₀' hm).mp hη').le hL hc⟩⟩

theorem target_not_computable (hN : 1 < Fintype.card T) {u : ℝ} (hu : 0 < u)
    (hnc : ¬ IsComputableReal u) (c : Calibrated G u) :
    ¬ IsComputableReal (∑ i : Sender J T, target u c.a c.b i) := by
  rw [target_sum]
  exact W_sum_not_computable (Fintype.card J) hN c.old c.a.lt_one hu c.read c.b.lt_one hnc

theorem capacity_not_computable (hN : 1 < Fintype.card T) {u : ℝ} (hu : 0 < u)
    (hnc : ¬ IsComputableReal u) (c : Calibrated G u)
    (hlower : target u c.a c.b ∈ (channel G c.l c.a c.b).region) :
    ¬ IsComputableReal (channel G c.l c.a c.b).sumCapacity := by
  rw [ScalarIC.sumCapacity_eq_of_price _ hlower c.price]
  exact target_not_computable G hN hu hnc c

end Networks.CoreScore
