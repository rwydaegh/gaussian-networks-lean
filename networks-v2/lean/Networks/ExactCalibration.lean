import Networks.ExactRoot
import Networks.ExactDyadic
import Networks.ExactComputable
import Networks.ExactSize

/-!
The choice of the five small gains precedes the choice of a core and of
its operating point. The radius is explicit. No physical relay coding or
information-theoretic hypothesis enters these scalar conclusions.
-/

noncomputable section
namespace Networks.Exact
open Set Filter Topology IsComputableReal

structure Calibration (k : ℕ) (T C₀ K : ℝ) where
  e : ℚ
  dg : ℚ
  l : ℚ
  u : ℚ
  b : ℚ
  hk : 0 < k
  hT : 0 < T
  hC₀ : 0 ≤ C₀
  hK : 0 ≤ K
  he : PosDyadic e
  hd : PosDyadic dg
  hl : PosDyadic l
  hu : PosDyadic u
  hb : PosDyadic b
  haT : T < D e ∧ D e < 2 * T
  hdT : T < D dg ∧ D dg < 2 * T
  hG : 0 < (k : ℝ) * D dg - C₀
  hGs : (k : ℝ) * D dg - C₀ < 1 / 20
  hlow : (k : ℝ) * D dg - C₀ < (l : ℝ) ^ 2
  hhigh : (l : ℝ) ^ 2 < 11 / 10 * ((k : ℝ) * D dg - C₀)
  hratio : (u : ℝ) / (l : ℝ) < min (1/10) (((k : ℝ) / ((k : ℝ) + 5 + 3*K)) / 2)
  hw : |D b - ((k : ℝ) * D dg - C₀) - f l u (1/2) + j l (1/2)| <
    ((k : ℝ) * D dg - C₀) / 100

variable {k : ℕ} {T C₀ K C : ℝ}

theorem exists_calibration (hk : 0 < k) (hT : 0 < T) (hs : T < 1 / (40 * (k : ℝ)))
    (hc : 0 ≤ C₀) (hcs : C₀ ≤ 3 * (k : ℝ) * T / 4) (hK : 0 ≤ K) :
    Nonempty (Calibration k T C₀ K) := by
  obtain ⟨e, d, l, u, b, he, hd, hl, hu, hb, haT, hdT, hG, hGs, hlo, hhi, hr, hw⟩ :=
    exists_exact_dyadic_gains hk hT hs hc hcs hK
  exact ⟨⟨e, d, l, u, b, hk, hT, hc, hK, he, hd, hl, hu, hb, haT, hdT, hG, hGs,
    hlo, by linarith only [hhi], hr, hw⟩⟩

namespace Calibration

variable (A : Calibration k T C₀ K)

def radius : ℝ := ((k : ℝ) * D A.dg - C₀) / 100

theorem radius_pos : 0 < A.radius := div_pos A.hG (by norm_num)

theorem l_pos : 0 < (A.l : ℝ) := by exact_mod_cast A.hl.1
theorem u_pos : 0 < (A.u : ℝ) := by exact_mod_cast A.hu.1

theorem slope : Real.sqrt 3 * ((A.u : ℝ) / A.l) < (k : ℝ) / ((k : ℝ) + 5 + 3*K) := by
  have hs : Real.sqrt 3 ≤ 2 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hr := (lt_min_iff.mp A.hratio).2
  linarith only [hr, mul_le_mul_of_nonneg_right hs (div_pos A.u_pos A.l_pos).le]

def IsSplit (C p : ℝ) : Prop :=
  p ∈ Ioo (1/3 : ℝ) (2/3) ∧ j A.l p + D A.b - f A.l A.u p = (k : ℝ) * D A.dg - C ∧
  0 < j A.l p ∧ j A.l p < (k : ℝ) * D A.dg - C ∧
  ∀ q ∈ Icc (0 : ℝ) 1, j A.l q + D A.b - f A.l A.u q = (k : ℝ) * D A.dg - C → q = p

theorem split_exists (hC : |C - C₀| < A.radius) : ∃ p, A.IsSplit C p := by
  apply exists_split A.hG A.hGs A.l_pos A.u_pos A.hlow A.hhigh A.hw
  rw [show (k : ℝ) * D A.dg - C - ((k : ℝ) * D A.dg - C₀) = -(C - C₀) by ring, abs_neg]
  exact hC

def p (C : ℝ) : ℝ :=
  if h : |C - C₀| < A.radius then Classical.choose (A.split_exists h) else 0

def U (C : ℝ) : ℝ := (k : ℝ) * k * (D A.e + D A.dg) + f A.l A.u (A.p C)

theorem split (hC : |C - C₀| < A.radius) : A.IsSplit C (A.p C) := by
  rw [p, dite_eq_left hC]
  exact Classical.choose_spec (A.split_exists hC)

theorem power (hC : |C - C₀| < A.radius) : A.p C ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨hl, hh⟩ := (A.split hC).1
  exact ⟨by linarith, by linarith⟩

theorem local_root (hC : |C - C₀| < A.radius) :
    ∀ᶠ x in 𝓝 C, A.p x ∈ Ioo (0 : ℝ) 1 ∧
      j A.l (A.p x) + D A.b - f A.l A.u (A.p x) = (k : ℝ) * D A.dg - x := by
  have hn : ∀ᶠ x in 𝓝 C, |x - C₀| < A.radius :=
    (continuousAt_id.sub continuousAt_const).abs.eventually (gt_mem_nhds hC)
  filter_upwards [hn] with x hx using ⟨A.power hx, (A.split hx).2.1⟩

theorem analyticAt_U (hC : |C - C₀| < A.radius) : AnalyticAt ℝ A.U C :=
  analyticAt_capacityResponse A.l_pos A.u_pos (A.local_root hC)

theorem deriv_U_pos (hC : |C - C₀| < A.radius) : 0 < deriv A.U C :=
  capacityResponse_deriv_pos A.l_pos A.u_pos (A.local_root hC)

theorem U_computable_iff (hC : |C - C₀| < A.radius) :
    IsComputableReal (A.U C) ↔ IsComputableReal C :=
  value_computable_iff A.l_pos A.u_pos (Ioo_subset_Icc_self (A.power hC)) (A.split hC).2.1
    (ratCast A.l) (ratCast A.u) (D_computable (ratCast A.b))
    ((natCast k).mul (D_computable (ratCast A.dg)))
    (((natCast k).mul (natCast k)).mul
      ((D_computable (ratCast A.e)).add (D_computable (ratCast A.dg))))

theorem U_size (hC : |C - C₀| < A.radius) : 0 < A.U C ∧ A.U C < 6 * (k : ℝ)^2 * T :=
  response_size A.hk A.hT A.haT A.hdT A.l_pos A.u_pos A.hC₀ A.hhigh
    (lt_min_iff.mp A.hratio).1 (Ioo_subset_Icc_self (A.power hC))

end Calibration
end Networks.Exact
