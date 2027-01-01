import Capacity.Operational
import Capacity.GaussianEntropy
import Capacity.Approx
import Capacity.Extract
import Capacity.Gaussian
import Letters.PackingCode

/-!
Two independent messages on a rational, memoryless vector channel. Power and
rates are per vector use. The region allows a single codeword to correlate
all coordinates at all times. Each transmitter has unit power.
-/

noncomputable section

namespace Networks.Vector

open Capacity.Channel Letters.Operational Filter
open scoped Topology

variable (H : Capacity.Channel)

/-- Each of the k vector symbols has d real coordinates. -/
def admissible (k : ℕ) (u : User (H.d*k)) : Prop :=
  u.energy (1 / (H.d : ℝ))

theorem admissible_iff (hd : 0 < H.d) (k : ℕ) (u : User (H.d*k)) :
    admissible H k u ↔ ∀ i, ‖u.X i‖ ^ 2 ≤ (k : ℝ) := by
  have he : ((H.d*k : ℕ) : ℝ) * (1 / (H.d : ℝ)) = k := by
    rw [Nat.cast_mul]
    field_simp
  simp only [admissible, User.energy, he]

/-- Joint error and both rates refer to the same pair of codebooks.
Rates are measured in nats per vector use. -/
def region : Set (ℝ × ℝ) :=
  {z | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
    ∃ k : ℕ, 0 < k ∧ N ≤ k ∧ ∃ u v : User (H.d*k),
      admissible H k u ∧ admissible H k v ∧
      z.1 - ε ≤ H.d * u.rate ∧ z.2 - ε ≤ H.d * v.rate ∧ H.jointError k u v ≤ ε}

theorem rate_eq (hd : 0 < H.d) {k : ℕ} (u : User (H.d*k)) :
    (H.d : ℝ) * u.rate = Real.log (Fintype.card u.M) / (k : ℝ) := by
  unfold User.rate
  rw [Nat.cast_mul]
  field_simp

def support (a b : ℝ) : ℝ :=
  sSup ((fun z : ℝ × ℝ => a * z.1 + b * z.2) '' region H)

def sumCapacity : ℝ := support H 1 1

/-- A unique maximizing pair at exactly one bit per vector use. The first
coordinate a is in nats, as are all rates in the operational region. -/
def oneBit (a : ℝ) : Prop :=
  sumCapacity H = Real.log 2 ∧
  {z ∈ region H | z.1 + z.2 = Real.log 2} = {(a, Real.log 2 - a)}

/-- The two marginal message informations in nats per vector use. -/
def info (k : ℕ) (u v : User (H.d*k)) : ℝ × ℝ :=
  ((through (H.lift k H.h11) u).messageInfo (through (H.lift k H.h12) v) 1 / k,
   (through (H.lift k H.h22) v).messageInfo (through (H.lift k H.h21) u) 1 / k)

theorem info_sum (k : ℕ) (u v : User (H.d*k)) :
    (info H k u v).1 + (info H k u v).2 = H.sumInfo k u v / k := by
  simp only [info, sumInfo, add_div]

/-- An arbitrary finite independent pair of uniform codebooks, without
a reliability or decoder performance constraint. -/
def information : Set (ℝ × ℝ) :=
  {x | ∃ k : ℕ, 0 < k ∧ ∃ u v : User (H.d*k),
    admissible H k u ∧ admissible H k v ∧ x = info H k u v}

theorem zero_mem : (0, 0) ∈ region H := by
  have hs (k : ℕ) : admissible H k (silence _) := by
    intro i
    change ‖(0 : Letters.Channel.Space (H.d*k))‖ ^ 2 ≤ _
    rw [norm_zero, zero_pow (by decide : 2 ≠ 0)]
    positivity
  refine ⟨le_rfl, le_rfl, fun ε hε N => ⟨N+1, Nat.succ_pos _, Nat.le_succ _,
    silence _, silence _, hs _, hs _, ?_, ?_, ?_⟩⟩
  · exact (sub_nonpos.mpr hε.le).trans (mul_nonneg (Nat.cast_nonneg _) (User.rate_nonneg _))
  · exact (sub_nonpos.mpr hε.le).trans (mul_nonneg (Nat.cast_nonneg _) (User.rate_nonneg _))
  · rw [jointError_silence]
    exact hε.le

theorem region_closed : IsClosed (region H) := by
  apply isClosed_of_closure_subset
  intro z hz
  have hx : 0 ≤ z.1 := closure_minimal
    (show region H ⊆ {w | 0 ≤ w.1} from fun _ hw => hw.1)
    (isClosed_le continuous_const continuous_fst) hz
  have hy : 0 ≤ z.2 := closure_minimal
    (show region H ⊆ {w | 0 ≤ w.2} from fun _ hw => hw.2.1)
    (isClosed_le continuous_const continuous_snd) hz
  refine ⟨hx, hy, ?_⟩
  intro ε hε N
  obtain ⟨w, hw, hwz⟩ := Metric.mem_closure_iff.mp hz (ε / 2) (by positivity)
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hwz
  obtain ⟨m, hm, hNm, c, d, hc, hd, h₁, h₂, he⟩ := hw.2.2 (ε / 2) (by positivity) N
  exact ⟨m, hm, hNm, c, d, hc, hd,
    by linarith only [h₁, (abs_lt.mp hwz.1).2],
    by linarith only [h₂, (abs_lt.mp hwz.2).2], by linarith only [he, hε]⟩

private theorem discounted (hd : 0 < H.d) {k : ℕ} (x y : User (H.d*k))
    {r ε : ℝ} (hε : ε ≤ 1) (he : x.error y 1 ≤ ε)
    (hr : r - ε ≤ H.d * x.rate) (hl : 1 / (k : ℝ) ≤ ε) :
    (r - ε) * (1 - ε) - ε ≤ x.messageInfo y 1 / k := by
  have hlog : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have he' : Real.log 2 / k ≤ ε :=
    (div_le_div_of_nonneg_right hlog (Nat.cast_nonneg _)).trans hl
  have h := sub_le_sub (mul_le_mul hr (sub_le_sub_left he 1)
    (sub_nonneg.mpr hε) (mul_nonneg (Nat.cast_nonneg _) x.rate_nonneg)) he'
  rw [rate_eq H hd, mul_comm _ (1 - x.error y 1), ← mul_div_assoc, ← sub_div] at h
  exact h.trans (div_le_div_of_nonneg_right (x.information_bounds y 1).1 (Nat.cast_nonneg _))

/-- The two Fano lower bounds hold on a common pair of words, even at
a boundary point of the region. The block length can be arbitrarily large. -/
theorem information_approx (hd : 0 < H.d) {z : ℝ × ℝ} (hz : z ∈ region H)
    {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    ∃ k : ℕ, 0 < k ∧ N ≤ k ∧ ∃ u v : User (H.d*k),
      admissible H k u ∧ admissible H k v ∧ H.jointError k u v ≤ δ ∧
      z.1 - δ ≤ (info H k u v).1 ∧ z.2 - δ ≤ (info H k u v).2 := by
  have ht (r : ℝ) : Tendsto (fun ε : ℝ => (r - ε) * (1 - ε) - ε)
      (𝓝[>] (0 : ℝ)) (𝓝 r) := by
    have hc : Continuous (fun ε : ℝ => (r - ε) * (1 - ε) - ε) := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < 1 ∧ ε < δ ∧
      z.1 - δ < (z.1 - ε) * (1 - ε) - ε ∧ z.2 - δ < (z.2 - ε) * (1 - ε) - ε := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)), mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ),
      (ht z.1).eventually (lt_mem_nhds (sub_lt_self _ hδ)),
      (ht z.2).eventually (lt_mem_nhds (sub_lt_self _ hδ))] with ε h₁ h₂ h₃ h₄ h₅
    exact ⟨h₁, h₂, h₃, h₄, h₅⟩
  obtain ⟨ε, hε, hε', hεδ, h₁, h₂⟩ := hev.exists
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < ε from hε)
  obtain ⟨k, hk, hNk, u, v, hu, hv, hr, hs, he⟩ := hz.2.2 ε hε (max N (m+1))
  have hl : 1 / (k : ℝ) ≤ ε :=
    (one_div_le_one_div_of_le (by positivity)
      (show (m : ℝ) + 1 ≤ (k : ℝ) by exact_mod_cast (le_max_right _ _).trans hNk)).trans hm.le
  exact ⟨k, hk, (le_max_left _ _).trans hNk, u, v, hu, hv, he.trans hεδ.le,
    h₁.le.trans (discounted H hd _ _ hε'.le ((H.first_error_le k u v).trans he) hr hl),
    h₂.le.trans (discounted H hd _ _ hε'.le ((H.second_error_le k u v).trans he) hs hl)⟩

theorem upper_approx (hd : 0 < H.d) {z : ℝ × ℝ} (hz : z ∈ region H)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ x ∈ information H, z.1 - δ ≤ x.1 ∧ z.2 - δ ≤ x.2 := by
  obtain ⟨k, hk, _, u, v, hu, hv, _, h₁, h₂⟩ := information_approx H hd hz hδ 0
  exact ⟨_, ⟨k, hk, u, v, hu, hv, rfl⟩, h₁, h₂⟩

theorem weighted_le (hd : 0 < H.d) {a b C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ x ∈ information H, a * x.1 + b * x.2 ≤ C) {z : ℝ × ℝ} (hz : z ∈ region H) :
    a * z.1 + b * z.2 ≤ C := by
  have hc : Continuous (fun ε : ℝ => a * (z.1 - ε) + b * (z.2 - ε)) := by fun_prop
  have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [sub_zero] at ht
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨x, hx, h₁, h₂⟩ := upper_approx H hd hz (show 0 < ε from hε)
  exact (add_le_add (mul_le_mul_of_nonneg_left h₁ ha)
    (mul_le_mul_of_nonneg_left h₂ hb)).trans (h x hx)

theorem support_le (hd : 0 < H.d) {a b C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ x ∈ information H, a * x.1 + b * x.2 ≤ C) : support H a b ≤ C := by
  refine csSup_le (Set.Nonempty.image _ ⟨_, zero_mem H⟩) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact weighted_le H hd ha hb h hz

private theorem direct_le (hd : 0 < H.d) {k : ℕ} (hk : 0 < k)
    (A : Matrix (Fin (H.d*k)) (Fin (H.d*k)) ℝ) (x y : User (H.d*k))
    {L : ℝ} (hA : ∀ w, ‖A.toEuclideanLin w‖ ≤ L * ‖w‖) (hx : admissible H k x) :
    (through A x).messageInfo y 1 / k ≤ H.d * ((1 + 2 * L^2 * (1 / (H.d : ℝ))) / 2) := by
  have hn := Nat.mul_pos hd hk
  have he : (through A x).energy (L^2 * (1 / (H.d : ℝ))) := by
    intro i
    calc
      ‖A.toEuclideanLin (x.X i)‖ ^ 2 ≤ (L * ‖x.X i‖)^2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hA _) _
      _ = L^2 * ‖x.X i‖^2 := mul_pow _ _ _
      _ ≤ L^2 * (((H.d*k : ℕ) : ℝ) * (1 / (H.d : ℝ))) :=
        mul_le_mul_of_nonneg_left (hx i) (sq_nonneg _)
      _ = _ := by ring
  have hm : (through A x).messageInfo y 1 / k =
      H.d * ((through A x).messageInfo y 1 / ((H.d*k : ℕ) : ℝ)) := by
    rw [Nat.cast_mul]
    field_simp
  rw [hm, User.information_per_use _ _ _ hn, ← User.row_eq _ _ _ false true]
  have hb := Letters.Channel.b_le 1 (through A x).input y.input hn
  have hp := (through A x).power_le hn he
  exact mul_le_mul_of_nonneg_left (by linarith only [hb, hp]) (Nat.cast_nonneg _)

theorem region_compact (hd : 0 < H.d) : IsCompact (region H) := by
  obtain ⟨L, hL⟩ := H.exists_directBound
  let C := (H.d : ℝ) * ((1 + 2 * L^2 * (1 / (H.d : ℝ))) / 2)
  have h : ∀ x ∈ information H, 1 * x.1 + 1 * x.2 ≤ C + C := by
    rintro _ ⟨k, hk, u, v, hu, hv, rfl⟩
    rw [one_mul, one_mul]
    exact add_le_add (direct_le H hd hk _ _ _ (fun w => (hL k hk w).1) hu)
      (direct_le H hd hk _ _ _ (fun w => (hL k hk w).2) hv)
  apply (isCompact_Icc (a := (0, 0)) (b := (C+C, C+C))).of_isClosed_subset
    (region_closed H)
  intro z hz
  have hu := weighted_le H hd zero_le_one zero_le_one h hz
  rw [one_mul, one_mul] at hu
  exact ⟨⟨hz.1, hz.2.1⟩, ⟨by linarith only [hu, hz.2.1], by linarith only [hu, hz.1]⟩⟩

theorem support_attained (hd : 0 < H.d) (a b : ℝ) :
    ∃ z ∈ region H, a * z.1 + b * z.2 = support H a b := by
  let f := fun z : ℝ × ℝ => a * z.1 + b * z.2
  have hf : Continuous f := by unfold f; fun_prop
  have hc := (region_compact H hd).image hf
  exact hc.sSup_mem (Set.Nonempty.image f ⟨_, zero_mem H⟩)

theorem le_support (hd : 0 < H.d) (a b : ℝ) {z : ℝ × ℝ} (hz : z ∈ region H) :
    a * z.1 + b * z.2 ≤ support H a b := by
  have hf : Continuous (fun z : ℝ × ℝ => a * z.1 + b * z.2) := by fun_prop
  exact le_csSup ((region_compact H hd).image hf).bddAbove ⟨z, hz, rfl⟩

/-- For an exposed sum, information pairs converge to the rate pair itself.
A rate-only limiting argument would give just a lower bound on each coordinate. -/
theorem mem_closure_information (hd : 0 < H.d) {z : ℝ × ℝ} (hz : z ∈ region H)
    (hu : ∀ x ∈ information H, x.1 + x.2 ≤ z.1 + z.2) : z ∈ closure (information H) := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨x, hx, h₁, h₂⟩ := upper_approx H hd hz (show 0 < ε / 2 by positivity)
  have h := hu x hx
  refine ⟨x, hx, ?_⟩
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
  constructor <;> constructor <;> linarith only [h, h₁, h₂, hε]

/-- Every sufficiently good information pair must give approximately
the same first coordinate. No rate of convergence is specified. -/
def stable (C a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ x ∈ information H, C - δ ≤ x.1 + x.2 → |x.1 - a| ≤ ε

theorem face_eq (hd : 0 < H.d) {C a : ℝ}
    (hu : ∀ x ∈ information H, x.1 + x.2 ≤ C) (hs : stable H C a)
    {z : ℝ × ℝ} (hz : z ∈ region H) (he : z.1 + z.2 = C) :
    z = (a, C - a) := by
  have hc := mem_closure_information H hd hz (by rw [he]; exact hu)
  have ha : |z.1 - a| ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨δ, hδ, h⟩ := hs (ε/2) (by positivity)
    obtain ⟨x, hx, hdist⟩ := Metric.mem_closure_iff.mp hc (min (ε/2) (δ/2)) (by positivity)
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hdist
    obtain ⟨h₁, h₂⟩ := hdist
    obtain ⟨h₁ε, h₁δ⟩ := lt_min_iff.mp h₁
    have h₂δ := (lt_min_iff.mp h₂).2
    have hh := h x hx (by linarith only [he, (abs_lt.mp h₁δ).2, (abs_lt.mp h₂δ).2])
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp hh).1, (abs_le.mp hh).2,
      (abs_lt.mp h₁ε).1, (abs_lt.mp h₁ε).2]
  have hza := sub_eq_zero.mp (abs_nonpos_iff.mp ha)
  exact Prod.ext hza (by change z.2 = C - a; linarith only [he, hza])

/-- An operational lower bound only on the sum suffices. There is no
lower-bound hypothesis on the maximizing shares. -/
theorem oneBit_of_bounds (hd : 0 < H.d) {a : ℝ}
    (hu : ∀ x ∈ information H, x.1 + x.2 ≤ Real.log 2)
    (hs : stable H (Real.log 2) a) (hl : Real.log 2 ≤ sumCapacity H) : oneBit H a := by
  have he : sumCapacity H = Real.log 2 :=
    le_antisymm (support_le H hd zero_le_one zero_le_one (by simpa only [one_mul] using hu)) hl
  obtain ⟨z, hz, hz'⟩ := support_attained H hd 1 1
  rw [one_mul, one_mul, ← sumCapacity, he] at hz'
  refine ⟨he, Set.ext fun w => ⟨fun hw => Set.mem_singleton_iff.mpr
    (face_eq H hd hu hs hw.1 hw.2), fun hw => ?_⟩⟩
  rw [Set.mem_singleton_iff, ← face_eq H hd hu hs hz hz'] at hw
  exact hw.symm ▸ (show z ∈ {y ∈ region H | y.1 + y.2 = Real.log 2} from ⟨hz, hz'⟩)

/-! Change coordinates from the half-power-per-coordinate convention
of Capacity. A rational rescaling keeps all four gain tables rational. -/

abbrev scaled (q : ℚ) : Capacity.Channel :=
  ⟨H.d, q • H.h11, q • H.h12, q • H.h21, q • H.h22⟩

private abbrev scaleUser {n : ℕ} (q : ℚ) (u : User n) : User n :=
  {u with X := fun i => (q : ℝ) • u.X i}

theorem scaled_lift (q : ℚ) (k : ℕ) (M : Matrix (Fin H.d) (Fin H.d) ℚ) :
    (scaled H q).lift k (q • M) = (q : ℝ) • H.lift k M := by
  ext i j
  obtain ⟨⟨a, t⟩, rfl⟩ := (finProdFinEquiv (m := H.d) (n := k)).surjective i
  obtain ⟨⟨b, u⟩, rfl⟩ := (finProdFinEquiv (m := H.d) (n := k)).surjective j
  rw [Matrix.smul_apply, lift_apply, lift_apply, Matrix.smul_apply]
  simp [mul_ite]

private theorem scaled_error (q : ℚ) (k : ℕ) (u v : User (H.d*k)) :
    (scaled H q).jointError k u v = H.jointError k (scaleUser q u) (scaleUser q v) := by
  have he (M : Matrix (Fin H.d) (Fin H.d) ℚ) (x : Letters.Channel.Space (H.d*k)) :
      ((scaled H q).lift k (q • M)).toEuclideanLin x =
        (H.lift k M).toEuclideanLin ((q : ℝ) • x) := by
    rw [scaled_lift, map_smul (Matrix.toEuclideanLin (𝕜 := ℝ)
      (m := Fin (H.d*k)) (n := Fin (H.d*k))), LinearMap.smul_apply, map_smul]
  change (law u v).real
    (failure₁ (through ((scaled H q).lift k (q • H.h11)) u)
      (through ((scaled H q).lift k (q • H.h12)) v) 1 ∪
     failure₂ (through ((scaled H q).lift k (q • H.h21)) u)
      (through ((scaled H q).lift k (q • H.h22)) v) 1) = _
  unfold failure₁ failure₂
  simp only [through, he]
  rfl

theorem scaled_mem (hd : 0 < H.d) {q : ℚ} (hq : (q : ℝ)^2 * H.d ≤ 2)
    {z : ℝ × ℝ} (hz : z ∈ (scaled H q).region) :
    (H.d * z.1, H.d * z.2) ∈ region H := by
  have en {k : ℕ} (u : User (H.d*k)) (hu : u.energy (1/2)) :
      admissible H k (scaleUser q u) := by
    rw [admissible_iff H hd]
    intro i
    change ‖(q : ℝ) • u.X i‖ ^ 2 ≤ (k : ℝ)
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    refine (mul_le_mul_of_nonneg_left (hu i) (sq_nonneg _)).trans ?_
    rw [Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  refine ⟨mul_nonneg (Nat.cast_nonneg _) hz.1, mul_nonneg (Nat.cast_nonneg _) hz.2.1, ?_⟩
  intro ε hε N
  have hε' : 0 < ε / (H.d : ℝ) := by positivity
  obtain ⟨k, hk, hNk, u, v, hu, hv, h₁, h₂, he⟩ := hz.2.2 (ε / H.d) hε' N
  have rat {r s : ℝ} (h : r - ε / H.d ≤ s) : H.d * r - ε ≤ H.d * s := by
    rw [sub_le_comm] at h
    have := (le_div_iff₀' (by positivity : 0 < (H.d : ℝ))).mp h
    linarith only [this]
  refine ⟨k, hk, hNk, _, _, en u hu, en v hv, rat h₁, rat h₂, ?_⟩
  exact (scaled_error H q k u v).symm.trans_le (he.trans (div_le_self hε.le (by exact_mod_cast hd)))

theorem scaled_capacity_le (hd : 0 < H.d) {q : ℚ} (hq : (q : ℝ)^2 * H.d ≤ 2) :
    (H.d : ℝ) * (scaled H q).capacity ≤ sumCapacity H := by
  rw [← le_div_iff₀' (by positivity : 0 < (H.d : ℝ))]
  refine csSup_le (Set.Nonempty.image _ ⟨_, (scaled H q).zero_mem⟩) ?_
  rintro _ ⟨z, hz, rfl⟩
  rw [le_div_iff₀' (by positivity : 0 < (H.d : ℝ)), mul_add]
  simpa only [one_mul, sumCapacity] using le_support H hd 1 1 (scaled_mem H hd hq hz)

variable {k : ℕ} {S T : Matrix (Fin (H.d*k)) (Fin (H.d*k)) ℝ}

private theorem choose_scale (hd : 0 < H.d) {U V : ℝ}
    (hU : U < (k : ℝ)) (hV : V < (k : ℝ)) :
    ∃ q : ℚ, 0 < (q : ℝ) ∧ (q : ℝ)^2 * H.d ≤ 2 ∧
      ((q : ℝ)^2)⁻¹ * U < (H.d : ℝ) * k / 2 ∧
      ((q : ℝ)^2)⁻¹ * V < (H.d : ℝ) * k / 2 := by
  let d := (H.d : ℝ)
  let r := Real.sqrt (2 / d)
  have hd' : 0 < d := by unfold d; positivity
  have hr : 0 < r := by unfold r; positivity
  have hr' : r^2 * d = 2 := by
    unfold r
    rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hd'.ne']
  have ht : Continuous (fun x : ℝ => x^2 * (d * k / 2)) := by fun_prop
  have hh : r^2 * (d * k / 2) = k := by
    rw [show r^2 * (d * k / 2) = r^2 * d * k / 2 by ring, hr']
    ring
  have hg : IsOpen {x : ℝ | 0 < x ∧ max U V < x^2 * (d * k / 2)} :=
    (isOpen_lt (continuous_const (y := (0 : ℝ))) (continuous_id (X := ℝ))).inter
      (isOpen_lt (continuous_const (y := max U V)) ht)
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hg r
    ⟨hr, (max_lt hU hV).trans_eq hh.symm⟩
  obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (sub_lt_self r hε)
  obtain ⟨hq, hq'⟩ := hb (show (q : ℝ) ∈ Metric.ball r ε by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith only [hq₁, hq₂, hε])
  have hq₀ : 0 < (q : ℝ)^2 := by positivity
  exact ⟨q, hq, (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hq.le hq₂.le 2) hd'.le).trans_eq hr',
    (inv_mul_lt_iff₀ hq₀).mpr (max_lt_iff.mp hq').1,
    (inv_mul_lt_iff₀ hq₀).mpr (max_lt_iff.mp hq').2⟩

private theorem scaled_transfer (q : ℚ) (hq : 0 < (q : ℝ))
    (M : Matrix (Fin H.d) (Fin H.d) ℚ) (A : Matrix (Fin (H.d*k)) (Fin (H.d*k)) ℝ) :
    (scaled H q).transfer k (q • M) (((q : ℝ)^2)⁻¹ • A) = H.transfer k M A := by
  rw [transfer, transfer, scaled_lift, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, smul_smul]
  rw [show (q : ℝ) * (q : ℝ) * ((q : ℝ)^2)⁻¹ = 1 by field_simp, one_smul]

end Networks.Vector

/-! Weighted Gaussian achievability. The sum theorem in Capacity.Achieve
does not retain the two marginal informations separately. Here we adapt
its private-layer packing and the finite quantizer from Capacity.Approx,
keeping both coordinates until after applying the two weights. -/

namespace Networks.Vector.Coding

open Capacity.Channel
open MeasureTheory Filter Letters Letters.Packing Letters.Channel
open scoped Topology Matrix

variable {n : ℕ} {I J : Type} [Fintype I] [Fintype J]

private def singleSender (p : Entropy.Law I) (U : I → Space n) : Sender n :=
  letI : MeasurableSpace I := ⊤
  { W := Unit
    I := I
    r := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩
    q := fun _ => p
    X := U }

private theorem single_energy (p : Entropy.Law I) (U : I → Space n) :
    (∫ i, ‖(singleSender p U).X i.2‖ ^ 2 ∂(singleSender p U).joint.dist) =
      ∑ i, p.prob i * ‖U i‖ ^ 2 := by
  rw [Entropy.Law.integral_dist, Fintype.sum_prod_type]
  change (∑ _ : Unit, ∑ i, ((1 : ℝ) * p.prob i) • ‖U i‖ ^ 2) = _
  simp

private abbrev imageSender (A : Matrix (Fin n) (Fin n) ℝ) (u : Sender n) : Sender n :=
  {u with X := fun i => A.toEuclideanLin (u.X i)}

private theorem private_info (A B : Matrix (Fin n) (Fin n) ℝ)
    (p : Entropy.Law I) (q : Entropy.Law J) (U : I → Space n) (V : J → Space n)
    (s t : Bool) :
    (imageSender A (singleSender p U)).output (imageSender B (singleSender q V)) 1 s t -
      (imageSender B (singleSender q V)).residual 1 =
    Entropy.entropy (ShiftLaw.mix p q)
        (fun ij => A.toEuclideanLin (U ij.1) + B.toEuclideanLin (V ij.2)) -
      Entropy.entropy q (fun j => B.toEuclideanLin (V j)) := by
  have hm (C : Matrix (Fin n) (Fin n) ℝ) {K : Type} [Fintype K]
      (r : Entropy.Law K) (W : K → Space n) (i : Bool)
      (w : (imageSender C (singleSender r W)).W) :
      (imageSender C (singleSender r W)).selected i w = r := by
    cases i
    · simp only [Sender.selected, Bool.false_eq_true, ite_false]
      change (singleSender r (fun i => C.toEuclideanLin (W i))).marginal = r
      cases r with
      | mk prob nonneg total =>
        unfold Sender.marginal
        congr 1
        funext i
        change (∑ _ : Unit, (1 : ℝ) * prob i) = prob i
        simp
    · rfl
  simp only [Sender.output, Sender.residual, hm, one_smul]
  change (∑ _ : Unit, 1 * ∑ _ : Unit, 1 * Entropy.entropy (ShiftLaw.mix p q)
      (fun ij => A.toEuclideanLin (U ij.1) + B.toEuclideanLin (V ij.2))) -
    (∑ _ : Unit, 1 * Entropy.entropy q (fun j => B.toEuclideanLin (V j))) = _
  simp

private def ReliableReceiver (A B : Matrix (Fin n) (Fin n) ℝ) (u v : Sender n)
    (s p : ℝ) : Prop :=
  ∃ f : ℕ → ℝ, Tendsto f atTop (𝓝 0) ∧ ∀ m : ℕ,
    let C := Fin (size m n 0)
    let P := Fin (size m n s)
    let R := Fin (size m n p)
    ∃ read : u.Book C P m × v.Book C R m → (Fin m → Space n) → C × P,
      (∀ w, Measurable (read w)) ∧ ∀ i j, (u.blockLaw v C P C R m).real
        {w | read w.1 ((fun t => A.toEuclideanLin (u.word w.1.1 i t)) +
          (fun t => B.toEuclideanLin (v.word w.1.2 j t)) + w.2) ≠ i} ≤ f m

private theorem reliable (A B : Matrix (Fin n) (Fin n) ℝ) (u v : Sender n)
    (hn : 0 < n) {s δ : ℝ} (p : ℝ) (hs : 0 ≤ s) (hδ : 0 < δ)
    (h : ∀ i j, 0 < rate n s 0 0 i j → rate n s 0 0 i j + δ <
      (imageSender A u).output (imageSender B v) 1 i j - (imageSender B v).residual 1) :
    ReliableReceiver A B u v s p := by
  let x := imageSender A u
  let y := imageSender B v
  refine ⟨_, receiverRisk_tendsto x y hs le_rfl le_rfl hδ h, ?_⟩
  intro m
  let := size_nonempty m n hs
  let := size_nonempty m n (le_refl (0 : ℝ))
  have hc (i j : Bool) (hc : 0 < count (Fin (size m n 0)) (Fin (size m n s))
      (Fin (size m n 0)) i j) : 0 < rate n s 0 0 i j := by
    refine lt_of_le_of_ne (rate_nonneg hs le_rfl le_rfl n i j) fun h => ?_
    exact hc.ne' (count_zero hn hs le_rfl le_rfl m h.symm)
  refine ⟨decoder x y 1 (rate n s 0 0) δ m, measurable_decoder_fixed x y 1 (rate n s 0 0) δ m, ?_⟩
  intro i j
  have he := decoder_error x y 1 (rate n s 0 0) δ m i j hc
  simp only [one_smul] at he
  exact he

private def sendRate (n : ℕ) (I δ : ℝ) := 2 * max (I - 2*δ) 0 / n

private theorem sendRate_nonneg (I δ : ℝ) : 0 ≤ sendRate n I δ :=
  div_nonneg (mul_nonneg (by norm_num) (le_max_right _ _)) (Nat.cast_nonneg _)

private theorem sendRate_margin (hn : 0 < n) (I : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (i j : Bool) (h : 0 < rate n (sendRate n I δ) 0 0 i j) :
    rate n (sendRate n I δ) 0 0 i j + δ < I := by
  have he : rate n (sendRate n I δ) 0 0 i j = max (I - 2*δ) 0 := by
    cases i <;> cases j <;> simp only [rate, add_zero, sendRate] <;> field_simp
  rw [he] at h ⊢
  have hp := (lt_max_iff.mp h).resolve_right (lt_irrefl _)
  rw [max_eq_left hp.le]
  linarith

variable (H : Capacity.Channel) {k : ℕ}

private theorem combine (hd : 0 < H.d) (hk : 0 < k)
    (u v : Sender (H.d*k)) {s p : ℝ} (hs : 0 ≤ s) (hp : 0 ≤ p)
    (hU : (∫ i, ‖u.X i.2‖ ^ 2 ∂u.joint.dist) < ((H.d*k : ℕ) : ℝ) * (1/2))
    (hV : (∫ i, ‖v.X i.2‖ ^ 2 ∂v.joint.dist) < ((H.d*k : ℕ) : ℝ) * (1/2))
    (h₁ : ReliableReceiver (H.lift k H.h11) (H.lift k H.h12) u v s p)
    (h₂ : ReliableReceiver (H.lift k H.h22) (H.lift k H.h21) v u p s) :
    (s / 2, p / 2) ∈ H.region := by
  obtain ⟨f, hf, h₁⟩ := h₁
  obtain ⟨g, hg, h₂⟩ := h₂
  have hn := Nat.mul_pos hd hk
  have he : Tendsto (fun m => f m + g m + u.powerRisk (1/2) m + v.powerRisk (1/2) m)
      atTop (𝓝 0) := by
    simpa only [zero_add] using
      (((hf.add hg).add (u.powerRisk_tendsto hU)).add (v.powerRisk_tendsto hV))
  have hx := tendsto_message_rate hn hs (le_refl (0 : ℝ))
  have hy := tendsto_message_rate hn hp (le_refl (0 : ℝ))
  rw [add_zero] at hx hy
  refine ⟨by positivity, by positivity, ?_⟩
  intro ε hε N
  obtain ⟨m, hm, hmN, hr, ht, herr⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((eventually_ge_atTop N).and ((hx.eventually (lt_mem_nhds (sub_lt_self _ hε))).and
      ((hy.eventually (lt_mem_nhds (sub_lt_self _ hε))).and
        (he.eventually (gt_mem_nhds hε)))))).exists
  let := size_nonempty m (H.d*k) hs
  let := size_nonempty m (H.d*k) hp
  let := size_nonempty m (H.d*k) (le_refl (0 : ℝ))
  obtain ⟨d, hd, hd'⟩ := h₁ m
  obtain ⟨e, he, he'⟩ := h₂ m
  obtain ⟨U, V, hu, hv, hU', hV', hw⟩ := H.extract_code k u v d e hd he hd' he'
  refine ⟨k*m, Nat.mul_pos hk hm, hmN.trans (Nat.le_mul_of_pos_left _ hk),
    U, V, hu, hv, ?_, ?_, hw.trans herr.le⟩
  · rw [hU']
    exact hr.le
  · rw [hV']
    exact ht.le


private theorem weighted_finite (hd : 0 < H.d) (hk : 0 < k) (p : Entropy.Law I)
    (q : Entropy.Law J) (U : I → Space (H.d*k)) (V : J → Space (H.d*k))
    (hU : (∑ i, p.prob i * ‖U i‖ ^ 2) < ((H.d*k : ℕ) : ℝ) * (1/2))
    (hV : (∑ j, q.prob j * ‖V j‖ ^ 2) < ((H.d*k : ℕ) : ℝ) * (1/2))
    {a b C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ z ∈ H.region, a * z.1 + b * z.2 ≤ C) :
    a * finiteInfo (H.lift k H.h11) (H.lift k H.h12) p q U V +
      b * finiteInfo (H.lift k H.h22) (H.lift k H.h21) q p V U ≤ ((H.d*k : ℕ) : ℝ) * C := by
  let A := finiteInfo (H.lift k H.h11) (H.lift k H.h12) p q U V
  let B := finiteInfo (H.lift k H.h22) (H.lift k H.h21) q p V U
  have hn := Nat.mul_pos hd hk
  have hc : Continuous (fun δ : ℝ => a * (A - 2*δ) + b * (B - 2*δ)) := by fun_prop
  have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [mul_zero, sub_zero] at ht
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hr : (sendRate (H.d*k) A δ / 2, sendRate (H.d*k) B δ / 2) ∈ H.region := by
    refine combine H hd hk (singleSender p U) (singleSender q V)
      (sendRate_nonneg _ _) (sendRate_nonneg _ _) ?_ ?_ ?_ ?_
    · rwa [single_energy]
    · rwa [single_energy]
    · refine reliable _ _ _ _ hn _ (sendRate_nonneg _ _) (show 0 < δ from hδ) ?_
      intro i j h
      rw [private_info]
      exact sendRate_margin hn _ hδ i j h
    · refine reliable _ _ _ _ hn _ (sendRate_nonneg _ _) (show 0 < δ from hδ) ?_
      intro i j h
      rw [private_info]
      exact sendRate_margin hn _ hδ i j h

  have hh := mul_le_mul_of_nonneg_left (h _ hr) (Nat.cast_nonneg (H.d*k) : (0 : ℝ) ≤ _)
  have he (x : ℝ) : ((H.d*k : ℕ) : ℝ) * (sendRate (H.d*k) x δ / 2) = max (x - 2*δ) 0 := by
    unfold sendRate
    field_simp
  dsimp only at hh
  rw [mul_add, mul_left_comm _ a, mul_left_comm _ b, he, he] at hh
  exact (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)).trans hh

open ProbabilityTheory Letters.Smoothed Letters.Quantize

section Quantized

variable {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    {μ : Measure Ω} {ν : Measure Γ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
section Finite

variable {I J : Type} [Fintype I] [Fintype J]
    [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace J] [MeasurableSingletonClass J]
    {F : Ω → I} {G : Γ → J}

omit [MeasurableSpace I] [MeasurableSingletonClass I] in
private theorem law_ext {p q : Letters.Entropy.Law I}
    (h : ∀ i, p.prob i = q.prob i) : p = q := by
  cases p
  cases q
  simp only [Letters.Entropy.Law.mk.injEq]
  exact funext h

private theorem mix_law (hF : Measurable F) (hG : Measurable G) :
    law (μ.prod ν) (Prod.map F G) = Letters.ShiftLaw.mix (law μ F) (law ν G) := by
  have h (i : I × J) :
      (law (μ.prod ν) (Prod.map F G)).prob i =
        (Letters.ShiftLaw.mix (law μ F) (law ν G)).prob i := by
    change (Measure.map (Prod.map F G) (μ.prod ν)).real {i} =
      (μ.map F).real {i.1} * (ν.map G).real {i.2}
    rw [← Measure.map_prod_map μ ν hF hG, ← Set.singleton_prod_singleton,
      measureReal_prod_prod]
  exact law_ext h

private theorem finiteInfo_eq (A B : Matrix (Fin n) (Fin n) ℝ)
    (hF : Measurable F) (hG : Measurable G) (U : I → Space n) (V : J → Space n) :
    smoothedInfoOf μ ν A B (U ∘ F) (V ∘ G) = finiteInfo A B (law μ F) (law ν G) U V := by
  unfold smoothedInfoOf finiteInfo
  change entropy (μ.prod ν)
    ((fun ij : I × J => A.toEuclideanLin (U ij.1) + B.toEuclideanLin (V ij.2)) ∘ Prod.map F G) -
    entropy ν ((fun j => B.toEuclideanLin (V j)) ∘ G) = _
  rw [finite_entropy (hF.prodMap hG), mix_law hF hG, finite_entropy hG]

private theorem energy_eq (hF : Measurable F) (U : I → Space n) :
    (∑ i, (law μ F).prob i * ‖U i‖ ^ 2) = ∫ x, ‖U (F x)‖ ^ 2 ∂μ := by
  have hi : Integrable (fun i => ‖U i‖ ^ 2) (μ.map F) := Integrable.of_finite
  rw [← integral_map hF.aemeasurable hi.aestronglyMeasurable, integral_fintype hi]
  rfl

end Finite

private theorem weighted_smoothed (hd : 0 < H.d) (hk : 0 < k)
    (X : Ω → Space (H.d*k)) (Y : Γ → Space (H.d*k))
    (hX : Measurable X) (hY : Measurable Y)
    (eX : Integrable (fun x => ‖X x‖ ^ 2) μ) (eY : Integrable (fun y => ‖Y y‖ ^ 2) ν)
    (pX : (∫ x, ‖X x‖ ^ 2 ∂μ) < ((H.d*k : ℕ) : ℝ) * (1 / 2))
    (pY : (∫ y, ‖Y y‖ ^ 2 ∂ν) < ((H.d*k : ℕ) : ℝ) * (1 / 2))
    {a b C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ z ∈ H.region, a * z.1 + b * z.2 ≤ C) :
    a * smoothedInfoOf μ ν (H.lift k H.h11) (H.lift k H.h12) X Y +
      b * smoothedInfoOf ν μ (H.lift k H.h22) (H.lift k H.h21) Y X ≤
      ((H.d*k : ℕ) : ℝ) * C := by
  have ht := ((tendsto_smoothedInfoOf (H.lift k H.h11) (H.lift k H.h12) hX hY eX eY).const_mul a).add
    ((tendsto_smoothedInfoOf (H.lift k H.h22) (H.lift k H.h21) hY hX eY eX).const_mul b)
  apply le_of_tendsto ht
  filter_upwards with m
  let Xq : Ω → Space (H.d*k) := quantizer m ∘ X
  let Yq : Γ → Space (H.d*k) := quantizer m ∘ Y
  let I := Set.range Xq
  let J := Set.range Yq
  let _ : Fintype I := (finite_range m X).fintype
  let _ : Fintype J := (finite_range m Y).fintype
  have hx : Measurable (Set.rangeFactorization Xq) :=
    ((quantizer m).measurable.comp hX).rangeFactorization
  have hy : Measurable (Set.rangeFactorization Yq) :=
    ((quantizer m).measurable.comp hY).rangeFactorization
  have hu : (∑ i, (law μ (Set.rangeFactorization Xq)).prob i * ‖(i : Space (H.d*k))‖ ^ 2) <
      ((H.d*k : ℕ) : ℝ) * (1/2) := by
    rw [energy_eq hx Subtype.val]
    exact (power_le hX.aemeasurable eX m).trans_lt pX
  have hv : (∑ j, (law ν (Set.rangeFactorization Yq)).prob j * ‖(j : Space (H.d*k))‖ ^ 2) <
      ((H.d*k : ℕ) : ℝ) * (1/2) := by
    rw [energy_eq hy Subtype.val]
    exact (power_le hY.aemeasurable eY m).trans_lt pY
  have hh := weighted_finite H hd hk _ _ Subtype.val Subtype.val hu hv ha hb h
  rw [← finiteInfo_eq _ _ hx hy, ← finiteInfo_eq _ _ hy hx] at hh
  exact hh

end Quantized

end Networks.Vector.Coding

namespace Networks.Vector

open Capacity.Channel Filter
open scoped Topology Matrix

variable (H : Capacity.Channel) {k : ℕ} {S T : Matrix (Fin (H.d*k)) (Fin (H.d*k)) ℝ}

/-- The intended message information of one Gaussian word, in nats. -/
def gaussianTerm (k : ℕ) (A B : Matrix (Fin H.d) (Fin H.d) ℚ)
    (S T : Matrix (Fin (H.d*k)) (Fin (H.d*k)) ℝ) : ℝ :=
  (Real.log (1 + H.transfer k A S + H.transfer k B T).det -
    Real.log (1 + H.transfer k B T).det) / 2

def gaussianWeighted (a b : ℝ) (k : ℕ)
    (S T : Matrix (Fin (H.d*k)) (Fin (H.d*k)) ℝ) : ℝ :=
  (a * gaussianTerm H k H.h11 H.h12 S T + b * gaussianTerm H k H.h22 H.h21 T S) / k

private theorem weighted_scaled (hd : 0 < H.d) (hk : 0 < k)
    (hS : S.PosSemidef) (hT : T.PosSemidef)
    (hU : S.trace < (H.d : ℝ) * k / 2) (hV : T.trace < (H.d : ℝ) * k / 2)
    {a b C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ z ∈ H.region, a * z.1 + b * z.2 ≤ C) :
    gaussianWeighted H a b k S T ≤ H.d * C := by
  have he := Coding.weighted_smoothed H hd hk (gaussianInput S) (gaussianInput T)
    (measurable_gaussianInput S) (measurable_gaussianInput T)
    (integrable_gaussianInput S) (integrable_gaussianInput T)
    (by rw [energy_gaussianInput hS, Nat.cast_mul, ← div_eq_mul_one_div]; exact hU)
    (by rw [energy_gaussianInput hT, Nat.cast_mul, ← div_eq_mul_one_div]; exact hV) ha hb h
  have h₁ := entropy_gaussianInput_pair (H.lift k H.h11) (H.lift k H.h12) hS hT
  have h₂ := entropy_gaussianInput_pair (H.lift k H.h22) (H.lift k H.h21) hT hS
  unfold propagatedGaussian at h₁ h₂
  rw [smoothedInfoOf, smoothedInfoOf, h₁, h₂, entropy_gaussianInput _ hS,
    entropy_gaussianInput _ hT, Nat.cast_mul] at he
  rw [gaussianWeighted, div_le_iff₀ (by positivity : 0 < (k : ℝ))]
  unfold gaussianTerm transfer
  linarith only [he]

private theorem weighted_strict (hd : 0 < H.d) (hk : 0 < k)
    (hS : S.PosSemidef) (hT : T.PosSemidef)
    (hU : S.trace < (k : ℝ)) (hV : T.trace < (k : ℝ))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    gaussianWeighted H a b k S T ≤ support H a b := by
  obtain ⟨q, hq, hp, hs, ht⟩ := choose_scale H hd hU hV
  have hq' : 0 ≤ ((q : ℝ)^2)⁻¹ := by positivity
  have hu : ∀ z ∈ (scaled H q).region, a * z.1 + b * z.2 ≤ support H a b / H.d := by
    intro z hz
    rw [le_div_iff₀' (by positivity : 0 < (H.d : ℝ)), mul_add, mul_left_comm _ a, mul_left_comm _ b]
    exact le_support H hd a b (scaled_mem H hd hp hz)
  have he := weighted_scaled (scaled H q) hd hk (hS.smul hq') (hT.smul hq')
    (by rw [Matrix.trace_smul, smul_eq_mul]; exact hs)
    (by rw [Matrix.trace_smul, smul_eq_mul]; exact ht) ha hb hu
  unfold gaussianWeighted gaussianTerm at he ⊢
  dsimp only [scaled] at he
  rw [scaled_transfer H q hq H.h11 S, scaled_transfer H q hq H.h12 T,
    scaled_transfer H q hq H.h21 S, scaled_transfer H q hq H.h22 T,
    mul_div_cancel₀ _ (by positivity : (H.d : ℝ) ≠ 0)] at he
  exact he

private theorem continuous_term (A B : Matrix (Fin H.d) (Fin H.d) ℚ)
    (hS : S.PosSemidef) (hT : T.PosSemidef) :
    ContinuousAt (fun r : ℝ => gaussianTerm H k A B (r • S) (r • T)) 1 := by
  let V := Matrix (Fin (H.d*k)) (Fin (H.d*k)) ℝ
  have ct (M : Matrix (Fin H.d) (Fin H.d) ℚ) (U : V) :
      Continuous (fun r : ℝ => H.transfer k M (r • U)) :=
    (continuous_const.matrix_mul (continuous_id.smul continuous_const)).matrix_mul continuous_const
  have ci : Continuous (fun _ : ℝ => (1 : V)) := continuous_const
  have ha := one_pos.trans_le
    (det_noise_ge_one ((H.transfer_psd A hS).add (H.transfer_psd B hT)))
  have hb := one_pos.trans_le (det_noise_ge_one (H.transfer_psd B hT))
  rw [← add_assoc] at ha
  exact ((((ci.add (ct A S)).add (ct B T)).matrix_det.continuousAt.log
      (by simpa only [Pi.add_apply, one_smul] using ha.ne')).sub
    ((ci.add (ct B T)).matrix_det.continuousAt.log
      (by simpa only [Pi.add_apply, one_smul] using hb.ne'))).div_const _

/-- Each marginal decoder treats the independent opposite word as noise.
The same covariance pair and the same two codebooks work at both receivers. -/
theorem gaussian_weighted_lower (hd : 0 < H.d) (hk : 0 < k)
    (hS : S.PosSemidef) (hT : T.PosSemidef)
    (hU : S.trace ≤ (k : ℝ)) (hV : T.trace ≤ (k : ℝ))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    gaussianWeighted H a b k S T ≤ support H a b := by
  have hc : ContinuousAt (fun r : ℝ => gaussianWeighted H a b k (r • S) (r • T)) 1 :=
    ((continuousAt_const.mul (continuous_term H H.h11 H.h12 hS hT)).add
      (continuousAt_const.mul (continuous_term H H.h22 H.h21 hT hS))).div_const _
  have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
  simp only [one_smul] at ht
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with r hr hr'
  have h₀ : 0 ≤ r := le_of_lt hr'
  have h₁ : r * (k : ℝ) < k := mul_lt_of_lt_one_left (by positivity) hr
  apply weighted_strict H hd hk (hS.smul h₀) (hT.smul h₀) _ _ ha hb
  · rw [Matrix.trace_smul, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left hU h₀).trans_lt h₁
  · rw [Matrix.trace_smul, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left hV h₀).trans_lt h₁

def weightedWitnesses (a b C : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, 0 < k ∧
    ∃ S T : Matrix (Fin (H.d*k)) (Fin (H.d*k)) ℝ,
      S.PosSemidef ∧ T.PosSemidef ∧ S.trace ≤ (k : ℝ) ∧ T.trace ≤ (k : ℝ) ∧
      C - ε ≤ gaussianWeighted H a b k S T

/-- Exact operational support from a finite-codebook upper bound and
Gaussian word covariances. Arbitrary nonnegative weights are allowed. -/
theorem support_eq (hd : 0 < H.d) {a b C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : ∀ x ∈ information H, a * x.1 + b * x.2 ≤ C)
    (hl : weightedWitnesses H a b C) : support H a b = C := by
  refine le_antisymm (support_le H hd ha hb hu) (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨k, hk, S, T, hS, hT, hU, hV, h⟩ := hl ε hε
  exact sub_le_iff_le_add.mp (h.trans (gaussian_weighted_lower H hd hk hS hT hU hV ha hb))

/-- Repeated channel matrices and the two independent full word
covariances determine a Gaussian sum rate in nats per vector use. -/
def gaussianSum (k : ℕ) (S T : Matrix (Fin (H.d*k)) (Fin (H.d*k)) ℝ) : ℝ :=
  Real.log (H.detRatio k S T) / (2 * k)

/-- Equal weights recover the determinant ratio for the joint sum. -/
theorem gaussianWeighted_one (hS : S.PosSemidef) (hT : T.PosSemidef) :
    gaussianWeighted H 1 1 k S T = gaussianSum H k S T := by
  obtain ⟨hb,hc⟩ := H.interference_det_pos hS hT
  have ha := one_pos.trans_le
    (det_noise_ge_one ((H.transfer_psd H.h11 hS).add (H.transfer_psd H.h12 hT)))
  have hd := one_pos.trans_le
    (det_noise_ge_one ((H.transfer_psd H.h21 hS).add (H.transfer_psd H.h22 hT)))
  rw [← add_assoc] at ha hd
  rw [gaussianWeighted, gaussianTerm, gaussianTerm, gaussianSum, detRatio,
    Real.log_div (mul_pos ha hd).ne' (mul_pos hb hc).ne', Real.log_mul ha.ne' hd.ne',
    Real.log_mul hb.ne' hc.ne', add_right_comm (1 : Matrix (Fin (H.d*k)) (Fin (H.d*k)) ℝ)
      (H.transfer k H.h21 S) (H.transfer k H.h22 T)]
  ring

/-- Gaussian lower bound with unit power, including singular matrices,
equality in either trace bound and arbitrary dependence within a codeword. -/
theorem gaussian_lower (hd : 0 < H.d) (hk : 0 < k)
    (hS : S.PosSemidef) (hT : T.PosSemidef)
    (hU : S.trace ≤ (k : ℝ)) (hV : T.trace ≤ (k : ℝ)) :
    gaussianSum H k S T ≤ sumCapacity H := by
  rw [← gaussianWeighted_one H hS hT]
  exact gaussian_weighted_lower H hd hk hS hT hU hV zero_le_one zero_le_one

/-- Gaussian witnesses only need to approach the claimed total. -/
def witnesses (C : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, 0 < k ∧
    ∃ S T : Matrix (Fin (H.d*k)) (Fin (H.d*k)) ℝ,
      S.PosSemidef ∧ T.PosSemidef ∧ S.trace ≤ (k : ℝ) ∧ T.trace ≤ (k : ℝ) ∧
      C - ε ≤ gaussianSum H k S T

theorem lower_of_witnesses (hd : 0 < H.d) {C : ℝ} (hl : witnesses H C) :
    C ≤ sumCapacity H := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨k, hk, S, T, hS, hT, hU, hV, h⟩ := hl ε hε
  exact sub_le_iff_le_add.mp (h.trans (gaussian_lower H hd hk hS hT hU hV))

theorem sum_eq (hd : 0 < H.d) {C : ℝ}
    (hu : ∀ x ∈ information H, x.1 + x.2 ≤ C) (hl : witnesses H C) :
    sumCapacity H = C :=
  le_antisymm (support_le H hd zero_le_one zero_le_one (by simpa only [one_mul] using hu))
    (lower_of_witnesses H hd hl)

/-- A finite-word information converse, its near-equality estimate,
and Gaussian covariance witnesses suffice for the exact operational face. -/
theorem oneBit_of_witnesses (hd : 0 < H.d) {a : ℝ}
    (hu : ∀ x ∈ information H, x.1 + x.2 ≤ Real.log 2)
    (hs : stable H (Real.log 2) a) (hl : witnesses H (Real.log 2)) : oneBit H a :=
  oneBit_of_bounds H hd hu hs (lower_of_witnesses H hd hl)

end Networks.Vector


namespace Networks.Vector

open Capacity.Channel Filter Letters.Operational Letters.Channel Letters.Smoothed MeasureTheory
open scoped Topology

variable (H : Capacity.Channel) {k : ℕ}

private theorem entropy_snd {n : ℕ} {Ω Θ : Type} [MeasurableSpace Ω] [MeasurableSpace Θ]
    {μ : Measure Ω} {ν : Measure Θ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (Y : Θ → Space n) : entropy (μ.prod ν) (fun w => Y w.2) = entropy ν Y := by
  have he (z : Space n) : density (μ.prod ν) (fun w => Y w.2) z = density ν Y z := by
    unfold density
    rw [integral_fun_snd (fun w => Letters.GaussianList.pdf 1 (z - Y w)),
      probReal_univ, one_smul]
  simp only [entropy, he]

private def reducedInfo (k : ℕ) (A B : Matrix (Fin H.d) (Fin H.d) ℚ)
    (u v : User (H.d*k)) (r : ℝ) : ℝ :=
  entropy (u.messages v)
    (fun w => r • ((H.lift k A).toEuclideanLin (u.X w.1) +
      (H.lift k B).toEuclideanLin (v.X w.2))) -
  entropy (u.messages v) (fun w => r • (H.lift k B).toEuclideanLin (v.X w.2))

private theorem scaled_book_info (q : ℚ) (hq : 0 < (q : ℝ)) (r : ℝ)
    (A B : Matrix (Fin H.d) (Fin H.d) ℚ) (u v : User (H.d*k)) :
    smoothedInfoOf (Letters.Fano.uniform u.M) (Letters.Fano.uniform v.M)
      ((scaled H q).lift k (q • A)) ((scaled H q).lift k (q • B))
      (fun i => (r / q) • u.X i) (fun j => (r / q) • v.X j) = reducedInfo H k A B u v r := by
  have he (M : Matrix (Fin H.d) (Fin H.d) ℚ) (x : Space (H.d*k)) :
      ((scaled H q).lift k (q • M)).toEuclideanLin ((r / q) • x) =
        r • (H.lift k M).toEuclideanLin x := by
    rw [scaled_lift, map_smul (Matrix.toEuclideanLin (𝕜 := ℝ)
      (m := Fin (H.d*k)) (n := Fin (H.d*k))), LinearMap.smul_apply, map_smul,
      smul_smul, mul_div_cancel₀ _ hq.ne']
  simp only [smoothedInfoOf, reducedInfo, he, smul_add, User.messages]
  rw [entropy_snd (μ := Letters.Fano.uniform u.M) (ν := Letters.Fano.uniform v.M)
    (fun j => r • (H.lift k B).toEuclideanLin (v.X j))]

private theorem weighted_book (hd : 0 < H.d) (hk : 0 < k)
    (u v : User (H.d*k)) (hu : admissible H k u) (hv : admissible H k v)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * reducedInfo H k H.h11 H.h12 u v r + b * reducedInfo H k H.h22 H.h21 v u r ≤
      k * support H a b := by
  have ht : r^2 * (k : ℝ) < k := mul_lt_of_lt_one_left (by positivity)
    (pow_lt_one₀ hr hr' (by norm_num))
  obtain ⟨q, hq, hp, hs, _⟩ := choose_scale H hd ht ht
  have hub : ∀ z ∈ (scaled H q).region, a * z.1 + b * z.2 ≤ support H a b / H.d := by
    intro z hz
    rw [le_div_iff₀' (by positivity : 0 < (H.d : ℝ)), mul_add, mul_left_comm _ a, mul_left_comm _ b]
    exact le_support H hd a b (scaled_mem H hd hp hz)
  have hc (x : User (H.d*k)) (hx : admissible H k x) :
      (∫ i, ‖(r / q) • x.X i‖ ^ 2 ∂Letters.Fano.uniform x.M) <
        ((H.d*k : ℕ) : ℝ) * (1/2) := by
    have hh (i : x.M) : ‖(r / q) • x.X i‖ ^ 2 ≤ ((q : ℝ)^2)⁻¹ * (r^2 * k) := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      refine (mul_le_mul_of_nonneg_left ((admissible_iff H hd k x).mp hx i)
        (sq_nonneg _)).trans_eq ?_
      rw [div_pow, div_eq_mul_inv]
      ring
    refine (integral_mono Integrable.of_finite (integrable_const _) hh).trans_lt ?_
    rw [integral_const, probReal_univ, one_smul, Nat.cast_mul, ← div_eq_mul_one_div]
    exact hs
  have he := Coding.weighted_smoothed (scaled H q) hd hk (fun i => (r / q) • u.X i)
    (fun i => (r / q) • v.X i) (measurable_of_finite _) (measurable_of_finite _)
    Integrable.of_finite Integrable.of_finite (hc u hu) (hc v hv) ha hb hub
  dsimp only [scaled] at he
  rw [scaled_book_info H q hq r H.h11 H.h12 u v, scaled_book_info H q hq r H.h22 H.h21 v u,
    Nat.cast_mul, mul_comm (H.d : ℝ), mul_assoc,
    mul_div_cancel₀ _ (by positivity : (H.d : ℝ) ≠ 0)] at he
  exact he

private theorem reducedInfo_limit (A B : Matrix (Fin H.d) (Fin H.d) ℚ)
    (u v : User (H.d*k)) {r : ℕ → ℝ} (hr : ∀ i, 0 ≤ r i) (hr' : ∀ i, r i ≤ 1)
    (ht : Tendsto r atTop (𝓝 1)) :
    Tendsto (fun n => reducedInfo H k A B u v (r n)) atTop
      (𝓝 ((through (H.lift k A) u).messageInfo (through (H.lift k B) v) 1)) := by
  have he (f : u.M × v.M → Space (H.d*k)) :
      Tendsto (fun n => entropy (u.messages v) (fun w => r n • f w)) atTop
        (𝓝 (entropy (u.messages v) f)) := by
    refine tendsto_entropy (measurable_of_finite _) (fun _ => measurable_of_finite _)
      (show Integrable (fun w => ‖f w‖^2) (u.messages v) from Integrable.of_finite) ?_ ?_
    · intro i w
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hr i)]
      exact pow_le_pow_left₀ (mul_nonneg (hr i) (norm_nonneg _)) (mul_le_of_le_one_left (norm_nonneg _) (hr' i)) _
    · intro w
      simpa only [one_smul] using ht.smul (tendsto_const_nhds (x := f w))
  rw [messageInfo_through]
  exact (he _).sub (he _)

/-- A finite uniform codebook is an admissible input law independently of
whether its original decoder is reliable. Repacking its symbols gives this
operational lower bound even when some words exhaust the power budget. -/
theorem information_le_support (hd : 0 < H.d) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {x : ℝ × ℝ} (hx : x ∈ information H) : a * x.1 + b * x.2 ≤ support H a b := by
  obtain ⟨k, hk, u, v, hu, hv, rfl⟩ := hx
  let r (n : ℕ) := 1 - (1/2 : ℝ)^n
  have hr (n : ℕ) : 0 ≤ r n :=
    sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  have hr' (n : ℕ) : r n < 1 := sub_lt_self _ (by positivity)
  have ht : Tendsto r atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num))
  have h₁ := reducedInfo_limit H H.h11 H.h12 u v hr (fun i => (hr' i).le) ht
  have h₂ := reducedInfo_limit H H.h22 H.h21 v u hr (fun i => (hr' i).le) ht
  simp only [info, ← mul_div_assoc, ← add_div]
  rw [div_le_iff₀' (by positivity : 0 < (k : ℝ))]
  apply le_of_tendsto ((h₁.const_mul a).add (h₂.const_mul b))
  exact Eventually.of_forall fun i => weighted_book H hd hk u v hu hv (hr i) (hr' i) ha hb

theorem support_le_iff (hd : 0 < H.d) {a b C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    support H a b ≤ C ↔ ∀ x ∈ information H, a * x.1 + b * x.2 ≤ C :=
  ⟨fun h _ hx => (information_le_support H hd ha hb hx).trans h,
   support_le H hd ha hb⟩

/-- Exact multi-letter support formula for unbounded block lengths. The
supremum is over finite independent uniform codebooks with per-word energy
ceilings. No computable modulus in the word length is asserted. -/
theorem support_information (hd : 0 < H.d) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    support H a b = sSup ((fun x : ℝ × ℝ => a * x.1 + b * x.2) '' information H) := by
  have hu : ∀ x ∈ information H, a * x.1 + b * x.2 ≤ support H a b :=
    (support_le_iff H hd ha hb).mp le_rfl
  have hB : BddAbove ((fun x : ℝ × ℝ => a * x.1 + b * x.2) '' information H) := by
    refine ⟨support H a b, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hu x hx
  obtain ⟨x, hx, _⟩ := upper_approx H hd (zero_mem H) zero_lt_one
  refine le_antisymm (support_le H hd ha hb (fun z hz => le_csSup hB ⟨z, hz, rfl⟩))
    (csSup_le (Set.Nonempty.image _ ⟨x, hx⟩) ?_)
  rintro _ ⟨z, hz, rfl⟩
  exact hu z hz

end Networks.Vector

namespace Networks.Vector

variable (H : Capacity.Channel)

/-- Apply the compact price argument to the absolute deviation from the
unique first rate. It yields one finite slope for both signs of the deviation. -/
private theorem deviation_bound (hd : 0 < H.d) {a : ℝ} (h : oneBit H a)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℝ, 1 ≤ n ∧ ∀ z ∈ region H,
      |z.1 - a| < ε + n * (Real.log 2 - (z.1 + z.2)) := by
  let loss (z : ℝ × ℝ) := Real.log 2 - (z.1 + z.2)
  let U (n : ℕ) := {z : ℝ × ℝ | |z.1 - a| < ε + n * max (loss z) 0}
  have hub (z : ℝ × ℝ) (hz : z ∈ region H) : z.1 + z.2 ≤ Real.log 2 := by
    rw [← h.1]
    simpa only [one_mul, sumCapacity] using le_support H hd 1 1 hz
  have hopen : ∀ n, IsOpen (U n) := by
    intro n
    exact isOpen_lt (continuous_fst.sub continuous_const).abs (continuous_const.add
      (continuous_const.mul
        ((continuous_const.sub (continuous_fst.add continuous_snd)).max continuous_const)))
  have hmono : Monotone U := by
    intro m n hmn z hz
    exact lt_of_lt_of_le hz (add_le_add_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmn) (le_max_right (loss z) 0)) _)
  have hcov : region H ⊆ ⋃ n, U n := by
    intro z hz
    apply Set.mem_iUnion.mpr
    rcases (hub z hz).eq_or_lt with he | lt
    · have hmem : z ∈ {y ∈ region H | y.1 + y.2 = Real.log 2} := ⟨hz, he⟩
      rw [h.2, Set.mem_singleton_iff] at hmem
      exact ⟨0, by simp [U, hmem, hε]⟩
    · have hpos : 0 < loss z := sub_pos.mpr lt
      obtain ⟨n, hn⟩ := exists_nat_gt ((|z.1 - a| - ε) / loss z)
      refine ⟨n, ?_⟩
      change |z.1 - a| < ε + n * max (loss z) 0
      rw [max_eq_left hpos.le]
      linarith only [(div_lt_iff₀ hpos).mp hn]
  obtain ⟨N, hN⟩ := (region_compact H hd).elim_directed_cover U hopen hcov hmono.directed_le
  refine ⟨↑(N+1 : ℕ), by exact_mod_cast Nat.succ_pos N, fun z hz => ?_⟩
  have hu : |z.1 - a| < ε + ↑(N+1 : ℕ) * max (loss z) 0 :=
    hmono (Nat.le_succ N) (hN hz)
  rw [max_eq_left (show 0 ≤ loss z from sub_nonneg.mpr (hub z hz))] at hu
  exact hu

/-- Operational uniqueness also forces uniform stability over information
pairs from all finite codebooks, including those with arbitrary decoders. -/
theorem stable_of_oneBit (hd : 0 < H.d) {a : ℝ} (h : oneBit H a) :
    stable H (Real.log 2) a := by
  intro ε hε
  obtain ⟨n, hn, hu⟩ := deviation_bound H hd h (show 0 < ε / 2 by positivity)
  have hn' : 0 < n := zero_lt_one.trans_le hn
  refine ⟨ε / 2 / n, by positivity, ?_⟩
  intro x hx hsum
  have bound (p : ℝ) (hp : 0 ≤ p) :
      ∃ z ∈ region H, p * x.1 + n * x.2 ≤ p * z.1 + n * z.2 := by
    obtain ⟨z, hz, he⟩ := support_attained H hd p n
    exact ⟨z, hz, (information_le_support H hd hp hn'.le hx).trans_eq he.symm⟩
  have hl := (le_div_iff₀' hn').mp (sub_le_comm.mp hsum)
  rw [abs_le]
  constructor
  · obtain ⟨z, hz, h₁⟩ := bound (n-1) (sub_nonneg.mpr hn)
    linarith only [h₁, hl, (abs_lt.mp (hu z hz)).1]
  · obtain ⟨z, hz, h₂⟩ := bound (n+1) (by positivity)
    linarith only [h₂, hl, (abs_lt.mp (hu z hz)).2]

/-- Characterization of the one-bit singleton by finite mutual informations.
The approximants in the middle condition only have to approach the total. -/
theorem oneBit_iff (hd : 0 < H.d) {a : ℝ} :
    oneBit H a ↔ (∀ x ∈ information H, x.1 + x.2 ≤ Real.log 2) ∧
      (∀ ε : ℝ, 0 < ε → ∃ x ∈ information H, Real.log 2 - ε ≤ x.1 + x.2) ∧
      stable H (Real.log 2) a := by
  constructor
  · intro h
    refine ⟨fun x hx => ?_, ?_, stable_of_oneBit H hd h⟩
    · rw [← h.1]
      simpa only [one_mul, sumCapacity] using information_le_support H hd zero_le_one zero_le_one hx
    · intro ε hε
      have hm : (a, Real.log 2 - a) ∈ {z ∈ region H | z.1 + z.2 = Real.log 2} := by
        rw [h.2]
        exact Set.mem_singleton _
      obtain ⟨x, hx, hr, hs⟩ := upper_approx H hd hm.1 (show 0 < ε / 2 by positivity)
      exact ⟨x, hx, by dsimp only at hr hs; linarith only [hr, hs]⟩
  · rintro ⟨hu, hl, hs⟩
    apply oneBit_of_bounds H hd hu hs
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨x, hx, h⟩ := hl ε hε
    apply sub_le_iff_le_add.mp
    exact h.trans (by simpa only [one_mul, sumCapacity] using
      information_le_support H hd zero_le_one zero_le_one hx)

end Networks.Vector

#print axioms Networks.Vector.oneBit_of_witnesses
#print axioms Networks.Vector.sum_eq
#print axioms Networks.Vector.support_eq
#print axioms Networks.Vector.region_compact
#print axioms Networks.Vector.support_information
#print axioms Networks.Vector.oneBit_iff
