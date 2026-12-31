import Capacity.Model
import Letters.CodeFano

/-! Operational sum capacity per real coordinate. One use has d coordinates,
so a k-use encoder has d*k entries. The power test is applied to the
transmitted word before any channel matrix acts. -/

noncomputable section

namespace Capacity.Channel

open Letters.Operational MeasureTheory Filter
open scoped Topology

variable {n : ℕ}

/-- Only the word changes. In particular, two transformed encoders for
the same sender use precisely the same message in the joint experiment. -/
abbrev through (A : Matrix (Fin n) (Fin n) ℝ) (u : User n) : User n :=
  {u with X := fun i => A.toEuclideanLin (u.X i)}

variable (H : Capacity.Channel) (k : ℕ) (u v : User (H.d*k))

/-- The probability that at least one receiver fails. The factors of one
in the scalar-channel library leave the transformed interference unchanged. -/
def jointError : ℝ :=
  (law u v).real
    (failure₁ (through (H.lift k H.h11) u) (through (H.lift k H.h12) v) 1 ∪
     failure₂ (through (H.lift k H.h21) u) (through (H.lift k H.h22) v) 1)

/-- Sum of the two message mutual informations, in nats for the whole word.
At receiver two the second sender supplies the desired message. -/
def sumInfo : ℝ :=
  (through (H.lift k H.h11) u).messageInfo (through (H.lift k H.h12) v) 1 +
  (through (H.lift k H.h22) v).messageInfo (through (H.lift k H.h21) u) 1

/-- Entropy form of one receiver's information. The two entropies use
the same product law. In the second one only the interference remains. -/
theorem messageInfo_through (A B : Matrix (Fin n) (Fin n) ℝ) (x y : User n) :
    (through A x).messageInfo (through B y) 1 =
      Letters.Smoothed.entropy (x.messages y)
        (fun w => A.toEuclideanLin (x.X w.1) + B.toEuclideanLin (y.X w.2)) -
      Letters.Smoothed.entropy (x.messages y)
        (fun w => B.toEuclideanLin (y.X w.2)) := by
  have ho : Letters.Channel.output 1 (through A x).input (through B y).input true true =
      Letters.Smoothed.entropy (x.messages y)
        (fun w => A.toEuclideanLin (x.X w.1) + (1 : ℝ) • B.toEuclideanLin (y.X w.2)) :=
    Letters.GaussianChannel.entropyGiven_indep (μ := x.messages y) (L := fun _ => ((), ()))
      measurable_const (measurable_of_finite _) (ProbabilityTheory.indepFun_const_right _ ((), ()))
  have hr : Letters.Channel.residual 1 (through A x).input (through B y).input =
      Letters.Smoothed.entropy (x.messages y)
        (fun w => (1 : ℝ) • B.toEuclideanLin (y.X w.2)) :=
    Letters.GaussianChannel.entropyGiven_indep (μ := x.messages y) (L := fun _ => ())
      measurable_const (measurable_of_finite _) (ProbabilityTheory.indepFun_const_right _ ())
  rw [User.messageInfo_eq, ho, hr]
  simp only [one_smul]

/-- Both rates are in nats per coordinate. -/
def region : Set (ℝ × ℝ) :=
  {z | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
    ∃ k : ℕ, 0 < k ∧ N ≤ k ∧ ∃ u v : User (H.d*k),
      u.energy (1/2) ∧ v.energy (1/2) ∧ z.1 - ε ≤ u.rate ∧ z.2 - ε ≤ v.rate ∧
        H.jointError k u v ≤ ε}

/-- The quantity denoted by C/d in the paper. -/
def capacity : ℝ :=
  sSup ((fun z : ℝ × ℝ => z.1 + z.2) '' H.region)

theorem jointError_silence : H.jointError k (silence _) (silence _) = 0 := by
  have he (A B : Matrix (Fin (H.d*k)) (Fin (H.d*k)) ℝ) :
      failure₁ (through A (silence _)) (through B (silence _)) 1 = ∅ ∧
      failure₂ (through A (silence _)) (through B (silence _)) 1 = ∅ := by
    constructor <;> exact Set.eq_empty_of_forall_notMem fun _ h => h (Unit.ext _ _)
  rw [jointError, (he _ _).1, (he _ _).2, Set.union_empty, measureReal_empty]

theorem zero_mem : (0, 0) ∈ H.region := by
  have hs (m : ℕ) : (silence m).energy (1/2) := by
    intro i
    change ‖(0 : Letters.Channel.Space m)‖ ^ 2 ≤ _
    rw [norm_zero, zero_pow (by decide : 2 ≠ 0)]
    positivity
  refine ⟨le_rfl, le_rfl, fun ε hε N => ⟨N+1, Nat.succ_pos _, Nat.le_succ _,
    silence _, silence _, hs _, hs _, ?_, ?_, ?_⟩⟩
  · exact (sub_nonpos.mpr hε.le).trans (User.rate_nonneg _)
  · exact (sub_nonpos.mpr hε.le).trans (User.rate_nonneg _)
  · rw [jointError_silence]
    exact hε.le

theorem first_error_le :
    (through (H.lift k H.h11) u).error (through (H.lift k H.h12) v) 1 ≤
      H.jointError k u v := by
  rw [← first_error]
  exact measureReal_mono Set.subset_union_left

theorem second_error_le :
    (through (H.lift k H.h22) v).error (through (H.lift k H.h21) u) 1 ≤
      H.jointError k u v := by
  rw [← second_error]
  exact measureReal_mono Set.subset_union_right

private theorem fano_one (x y : User n) {p : ℝ} (he : x.error y 1 ≤ p) :
    (1 - p) * Real.log (Fintype.card x.M) - Real.log 2 ≤ x.messageInfo y 1 := by
  have hl : 0 ≤ Real.log (Fintype.card x.M) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := x.M))
  exact (sub_le_sub (mul_le_mul_of_nonneg_right (sub_le_sub_left he 1) hl)
    le_rfl).trans (x.information_bounds y 1).1

/-- The finite-code Fano inequality for the actual joint error. -/
theorem fano :
    (1 - H.jointError k u v) *
      (Real.log (Fintype.card u.M) + Real.log (Fintype.card v.M)) - 2 * Real.log 2 ≤
        H.sumInfo k u v := by
  rw [mul_add, two_mul, ← sub_add_sub_comm]
  have hf := add_le_add (fano_one _ _ (H.first_error_le k u v))
    (fano_one _ _ (H.second_error_le k u v))
  exact hf

private theorem discounted (x y : User n) {ε r : ℝ} (hn : 0 < n)
    (hε : ε ≤ 1) (he : x.error y 1 ≤ ε) (hr : r - ε ≤ x.rate)
    (hl : 1 / (n : ℝ) ≤ ε) :
    (r - ε) * (1 - ε) - ε ≤ x.messageInfo y 1 / (n : ℝ) := by
  rw [x.information_per_use y 1 hn]
  exact (sub_le_sub (mul_le_mul hr (sub_le_sub_left he 1)
    (sub_nonneg.mpr hε) x.rate_nonneg) hl).trans (x.fano y 1 hn)

theorem rate_sum_le (hd : 0 < H.d) {B : ℝ}
    (h : ∀ (k : ℕ), 0 < k → ∀ u v : User (H.d*k),
      u.energy (1/2) → v.energy (1/2) → H.sumInfo k u v ≤ (↑(H.d*k) : ℝ) * B) :
    ∀ z ∈ H.region, z.1 + z.2 ≤ B := by
  intro z hz
  let f := fun ε : ℝ => ((z.1 - ε) * (1 - ε) - ε) + ((z.2 - ε) * (1 - ε) - ε)
  have hc : Continuous f := by unfold f; fun_prop
  have ht : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (z.1 + z.2)) := by
    simpa [f] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with ε hε hε'
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < ε from hε)
  obtain ⟨m, hm, hNm, c, d, hc, hd', h₁, h₂, he⟩ := hz.2.2 ε hε (N + 1)
  have hn := Nat.mul_pos hd hm
  have hNm' := hNm.trans (Nat.le_mul_of_pos_left m hd)
  have hl : 1 / (↑(H.d*m) : ℝ) ≤ ε :=
    (one_div_le_one_div_of_le (by positivity)
      (show (N : ℝ) + 1 ≤ ↑(H.d*m) by exact_mod_cast hNm')).trans hN.le
  have hsum := add_le_add
    (discounted _ _ hn (le_of_lt hε') ((H.first_error_le m c d).trans he) h₁ hl)
    (discounted _ _ hn (le_of_lt hε') ((H.second_error_le m c d).trans he) h₂ hl)
  rw [← add_div] at hsum
  exact hsum.trans ((div_le_iff₀' (by positivity)).mpr (h m hm c d hc hd'))

/-- A bound for all independent uniform codebooks passes to the supremum
of reliable rates. No bound on the growth of the message sets is needed. -/
theorem capacity_le (hd : 0 < H.d) {B : ℝ}
    (h : ∀ (k : ℕ), 0 < k → ∀ u v : User (H.d*k),
      u.energy (1/2) → v.energy (1/2) → H.sumInfo k u v ≤ (↑(H.d*k) : ℝ) * B) :
    H.capacity ≤ B := by
  refine csSup_le (Set.Nonempty.image _ ⟨_, H.zero_mem⟩) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact H.rate_sum_le hd h z hz

/-- A common norm bound for the direct links at every block length.
No bound on the cross links is needed for finiteness. -/
def DirectBound (L : ℝ) : Prop :=
  ∀ k : ℕ, 0 < k → ∀ x : Letters.Channel.Space (H.d*k),
    ‖(H.lift k H.h11).toEuclideanLin x‖ ≤ L * ‖x‖ ∧
    ‖(H.lift k H.h22).toEuclideanLin x‖ ≤ L * ‖x‖

private theorem direct_info_le (A : Matrix (Fin n) (Fin n) ℝ) (x y : User n)
    (hn : 0 < n) {L : ℝ} (hA : ∀ w, ‖A.toEuclideanLin w‖ ≤ L * ‖w‖)
    (hx : x.energy (1/2)) :
    (through A x).messageInfo y 1 / (n : ℝ) ≤ (1 + L^2) / 2 := by
  have he : (through A x).energy (L^2 * (1/2)) := by
    intro i
    calc
      ‖A.toEuclideanLin (x.X i)‖ ^ 2 ≤ (L * ‖x.X i‖)^2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hA _) _
      _ = L^2 * ‖x.X i‖^2 := mul_pow _ _ _
      _ ≤ L^2 * (n * (1/2 : ℝ)) := mul_le_mul_of_nonneg_left (hx i) (sq_nonneg _)
      _ = _ := by ring
  rw [User.information_per_use _ _ _ hn, ← User.row_eq _ _ _ false true]
  have hb := Letters.Channel.b_le 1 (through A x).input y.input hn
  have hp := (through A x).power_le hn he
  linarith only [hb, hp]

theorem sumInfo_le (hd : 0 < H.d) {L : ℝ} (hL : H.DirectBound L)
    (hk : 0 < k) (hu : u.energy (1/2)) (hv : v.energy (1/2)) :
    H.sumInfo k u v ≤ (↑(H.d*k) : ℝ) * (1 + L^2) := by
  have hn := Nat.mul_pos hd hk
  apply (div_le_iff₀' (by positivity : 0 < (↑(H.d*k) : ℝ))).mp
  rw [sumInfo, add_div]
  refine (add_le_add (direct_info_le _ _ _ hn (fun w => (hL k hk w).1) hu)
    (direct_info_le _ _ _ hn (fun w => (hL k hk w).2) hv)).trans_eq ?_
  ring

theorem bddAbove (hd : 0 < H.d) {L : ℝ} (hL : H.DirectBound L) :
    BddAbove ((fun z : ℝ × ℝ => z.1 + z.2) '' H.region) := by
  refine ⟨1 + L^2, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact H.rate_sum_le hd (fun k hk u v => H.sumInfo_le k u v hd hL hk) z hz

theorem le_capacity (hd : 0 < H.d) {L : ℝ} (hL : H.DirectBound L)
    {z : ℝ × ℝ} (hz : z ∈ H.region) : z.1 + z.2 ≤ H.capacity :=
  le_csSup (H.bddAbove hd hL) ⟨z, hz, rfl⟩

/-- The approximating achievable pair may depend on the tolerance. -/
theorem le_capacity_of_approx (hd : 0 < H.d) {L : ℝ} (hL : H.DirectBound L)
    {B : ℝ} (h : ∀ ε : ℝ, 0 < ε → ∃ z ∈ H.region, B - ε ≤ z.1 + z.2) :
    B ≤ H.capacity := by
  by_contra! hlt
  obtain ⟨z, hz, hB⟩ := h ((B - H.capacity) / 2) (by linarith)
  linarith only [hlt, hB, H.le_capacity hd hL hz]

open Letters.Channel

/-- Recover one vector use from the coordinate-major word. -/
def timeSlice (x : Space (H.d*k)) (t : Fin k) : Space H.d :=
  WithLp.toLp 2 fun i => x (finProdFinEquiv (i,t))

theorem norm_sq_timeSlice (x : Space (H.d*k)) :
    ‖x‖^2 = ∑ t, ‖H.timeSlice k x t‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,
    ← finProdFinEquiv.sum_comp (fun i => (x i)^2), Fintype.sum_prod_type, Finset.sum_comm]
  simp only [EuclideanSpace.real_norm_sq_eq, timeSlice]

def realLink (M : Matrix (Fin H.d) (Fin H.d) ℚ) : Matrix (Fin H.d) (Fin H.d) ℝ :=
  M.map (fun q => (q : ℝ))

theorem timeSlice_lift (M : Matrix (Fin H.d) (Fin H.d) ℚ)
    (x : Space (H.d*k)) (t : Fin k) :
    H.timeSlice k ((H.lift k M).toEuclideanLin x) t =
      (H.realLink M).toEuclideanLin (H.timeSlice k x t) := by
  ext i
  change (∑ j, H.lift k M (finProdFinEquiv (i,t)) j * x j) =
    ∑ j, (M i j : ℝ) * x (finProdFinEquiv (j,t))
  rw [← finProdFinEquiv.sum_comp (fun j => H.lift k M (finProdFinEquiv (i,t)) j * x j),
    Fintype.sum_prod_type]
  simp [ite_mul]

/-- A direct-link norm bound passes to every block length. -/
theorem lift_bound (M : Matrix (Fin H.d) (Fin H.d) ℚ)
    {L : ℝ} (hL : 0 ≤ L) (h : ∀ w, ‖(H.realLink M).toEuclideanLin w‖ ≤ L * ‖w‖)
    (x : Space (H.d*k)) : ‖(H.lift k M).toEuclideanLin x‖ ≤ L * ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL (norm_nonneg _)), mul_pow,
    H.norm_sq_timeSlice k, H.norm_sq_timeSlice k x, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t _
  rw [H.timeSlice_lift, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h _) _

theorem exists_directBound : ∃ L, H.DirectBound L := by
  let A := (H.realLink H.h11).toEuclideanLin.toContinuousLinearMap
  let B := (H.realLink H.h22).toEuclideanLin.toContinuousLinearMap
  refine ⟨max ‖A‖ ‖B‖, fun k _ x => ⟨H.lift_bound k H.h11 (by positivity) ?_ x,
    H.lift_bound k H.h22 (by positivity) ?_ x⟩⟩
  · intro w
    exact (A.le_opNorm w).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · intro w
    exact (B.le_opNorm w).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

theorem region_bddAbove (hd : 0 < H.d) :
    BddAbove ((fun z : ℝ × ℝ => z.1 + z.2) '' H.region) := by
  obtain ⟨_, hL⟩ := H.exists_directBound
  exact H.bddAbove hd hL

theorem sum_le_capacity (hd : 0 < H.d) {z : ℝ × ℝ} (hz : z ∈ H.region) :
    z.1 + z.2 ≤ H.capacity :=
  le_csSup (H.region_bddAbove hd) ⟨z, hz, rfl⟩

theorem capacity_nonneg (hd : 0 < H.d) : 0 ≤ H.capacity := by
  simpa only [zero_add] using H.sum_le_capacity hd H.zero_mem

theorem approx_le_capacity (hd : 0 < H.d) {B : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ z ∈ H.region, B - ε ≤ z.1 + z.2) :
    B ≤ H.capacity := by
  obtain ⟨_, hL⟩ := H.exists_directBound
  exact H.le_capacity_of_approx hd hL h

end Capacity.Channel
