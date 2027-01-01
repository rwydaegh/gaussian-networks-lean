import Networks.RangePlans
import Networks.RangeBranchName
import Networks.RangeOrdinary
import Networks.RangeSegment
import Networks.RangeResponse

/-! Effective trial values at all rational points of a valid segment. -/

noncomputable section
namespace Networks.Range
open Filter Set

def queryZ (p : GridQuery) : ℝ := max 0 (min 1 (p.2.2.val : ℝ))

theorem queryZ_mem (p : GridQuery) : queryZ p ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

namespace Plan

variable {L n : ℕ} {r T ρ : ℚ} (d : Plan L r T ρ)

private theorem ordinary_eval (o : Contact) (n : ℕ) (hL : 2 ≤ L) (hr : 0 < r) :
    Effective (fun _ : GridQuery => oldRate L n r o) := by
  have hw : QR (fun _ : GridQuery => (1 : ℝ) / L) := by
    simpa using QR.const (α := GridQuery) ((1 : ℚ) / L)
  exact ((CContact.const o).rate hr hw (fun _ => ordinary_rank hL)).mulQR
    (QR.natCast (Computable.const n))

private theorem horizontal_eval (hg : d.ComputableGains) (hL : 0 < L) (hr : 0 < r) :
    Effective (fun p : ℕ × ℕ => L * ∑ i, (d.x p i).rate r
      (Contact.horizontalRank L (selectIndex d.N d.hN p) i)) := by
  apply Effective.mulQR _ (QR.natCast (Computable.const L))
  refine Effective.sum_fin (F := fun i p => (d.x p i).rate r
    (Contact.horizontalRank L (selectIndex d.N d.hN p) i)) ?_
  intro i
  exact (hg.hor i).rate hr (Contact.horizontalRank_qr d.N d.hN L i)
    fun p => rank_interval hL (gridPoint_mem_Icc _ _ (selectIndex d.N d.hN p).2 i)

private def w (old : ℝ) (m : ℕ) (p : GridQuery) : ℝ :=
  (d.v old (queryPair m p).1 (queryPair m p).2).rank L (queryPair m p).1 (queryZ p)

private theorem w_qr (old : ℝ) (m : ℕ) : QR (d.w old m) := by
  have hq := queryPair_comp m
  have hw := (Contact.verticalRank_qr d.N d.hN L).comp hq
  have hm : QR (fun p => gridMu (queryPair m p).1) := by
    simpa only [gridMu, Rat.cast_one, Rat.cast_ofNat] using
      (QR.const 1).div ((QR.const 2).natPow (Computable.fst.comp hq))
  have hz : QR queryZ := qr_clamp_qcode (Computable.snd.comp Computable.snd)
  have hc : QR (fun _ : GridQuery => 3 * (L : ℝ)) := by
    simpa using QR.const (α := GridQuery) (3 * L)
  exact hw.add (((hm.pow 5).div hc).mul hz)

private theorem w_bounds (old : ℝ) (hL : 0 < L) {m : ℕ} (hm : d.N ≤ m) (p : GridQuery) :
    0 < d.w old m p ∧ d.w old m p < 1 := by
  let a := queryPair m p
  let u := d.v old a.1 a.2
  obtain ⟨hl,hu⟩ := vertical_bounds hL (selectIndex d.N d.hN a) u rfl
  have he : (selectIndex d.N d.hN a).1.1 = a.1 :=
    max_eq_right (hm.trans (le_max_left m p.1))
  rw [he] at hu
  obtain ⟨hw,hw',_⟩ := Vertical.rank_change (h := a.1) (v := u) hL (queryZ_mem p)
  have hc : 0 < Contact.margin L := by unfold Contact.margin; positivity
  exact ⟨(hc.trans_le hl).trans_le hw, hw'.trans_lt (hu.trans_lt (by linarith))⟩

theorem core_eval (hg : d.ComputableGains) (hL : 2 ≤ L) (hr : 0 < r)
    (n : ℕ) (o : Contact) {m : ℕ} (hm : d.N ≤ m) :
    Effective (fun p : GridQuery =>
      (d.v (oldRate L n r o) (queryPair m p).1 (queryPair m p).2).rate L
        (queryPair m p).1 (queryZ p)) := by
  have hl : 0 < L := by omega
  have hv := (hg.vert.comp (queryPair_comp m)).rate hr (d.w_qr (oldRate L n r o) m)
    (d.w_bounds _ hl hm)
  exact ((ordinary_eval o n hL hr).add ((d.horizontal_eval hg hl hr).comp (queryPair_comp m))).add
    (hv.mulQR (QR.natCast (Computable.const L)))

theorem identity_upper (hg : d.ComputableGains) (hL : 2 ≤ L) (hr : 0 < r)
    (n : ℕ) (o : Contact) :
    SegmentUpperApprox (fun h j z => branchRate h j + (d.v (oldRate L n r o) h j).rate L h z) := by
  apply segment_upper_of_effective
  filter_upwards [eventually_ge_atTop d.N] with m hm
  exact (effective_branch m).add (d.core_eval hg hL hr n o hm)

theorem calibrated_upper (hg : d.ComputableGains) (hL : 2 ≤ L) (hr : 0 < r)
    (n : ℕ) (o : Contact) {k : ℕ} {K : ℝ} (A : Exact.Calibration k T (centerRate L n r T o) K) :
    SegmentUpperApprox (fun h j z => branchRate h j +
      A.U ((d.v (oldRate L n r o) h j).rate L h z)) := by
  have hl : 0 < L := by omega
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((d.curve hl hr' (oldRate L n r o)).near A.radius_pos)
  apply segment_upper_of_effective
  filter_upwards [eventually_ge_atTop d.N,eventually_ge_atTop N] with m hm hm'
  refine (effective_branch m).add (effective_response A (d.core_eval hg hL hr n o hm) ?_)
  intro p
  exact hN _ (hm'.trans (le_max_left m p.1)) _ (Nat.mod_lt p.2.1 (by positivity))
    _ (queryZ_mem p)

end Plan
end Networks.Range

