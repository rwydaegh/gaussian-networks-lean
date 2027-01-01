import Networks.RangeDirection

/-! Simultaneous dyadic tests at all nine readout coordinates. -/

noncomputable section

namespace Networks.Range

open Filter Set

/-- Two physical gain numerators and their dyadic denominators. -/
structure Contact where
  m : ℕ
  n : ℕ
  k : ℕ
  l : ℕ

namespace Contact

def b (c : Contact) : ℝ := (c.m : ℝ) / 2^c.n
def d (c : Contact) : ℝ := (c.k : ℝ) / 2^c.l
def rate (c : Contact) (r w : ℝ) : ℝ := fixedRate (c.b^2) (r*c.d^2) w
def price (c : Contact) (r w : ℝ) : ℝ := fixedPrice (c.b^2) (r*c.d^2) w

def Good (c : Contact) (r T ρ w s ε : ℝ) : Prop :=
  0 < c.b ∧ 0 < c.d ∧ |c.b^2 / w - T| < ρ ∧ |r * c.d^2 / (1 - w) - T| < ρ ∧
  |c.rate r w - Real.log (1 + T) / 2| < ε ∧ |c.price r w - s| < ε

def horizontalRank (L : ℕ) (q : GridIndex) (i : Fin 8) : ℝ :=
  gridIndexPoint q i / (3 * L)

def verticalRank (L : ℕ) (q : GridIndex) : ℝ :=
  (gridSegmentPoint q 0).2 / (3 * L)

def assembled (L : ℕ) (q : GridIndex) (r old : ℝ)
    (x : Fin 8 → Contact) (y : Contact) : Vertical where
  constant := old + L * ∑ i, (x i).rate r (horizontalRank L q i)
  P := y.b^2
  Q := r * y.d^2
  w := verticalRank L q

theorem base_height (q : GridIndex) : (gridSegmentPoint q 0).2 ∈ Icc (1/2 : ℝ) (3/4) := by
  have hh : (∑ i, (gridIndexPoint q i)^2) ≤ 8 := by
    calc
      _ ≤ ∑ _i : Fin 8, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        obtain ⟨hl,hu⟩ := gridPoint_mem_Icc _ q.1.2 q.2 i
        change gridPoint q.1.1 q.1.2 i ^ 2 ≤ 1
        exact pow_le_one₀ (by linarith) (by linarith)
      _ = _ := by simp
  have hl : 0 ≤ ∑ i, (gridIndexPoint q i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  change (3/4 - (∑ i, (gridIndexPoint q i)^2) / 32 + gridEpsilon q.1.1 * 0) ∈ _
  constructor <;> linarith

def margin (L : ℕ) : ℝ := 1 / (6 * L)

private theorem rank_bounds {L : ℕ} (hL : 0 < L) {x : ℝ} (hx : x ∈ Icc (1/2 : ℝ) (3/4)) :
    margin L ≤ x / (3 * L) ∧ x / (3 * L) + 1 / (3 * L) ≤ 1 - margin L := by
  have hl : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hp : (0 : ℝ) < L := by positivity
  unfold margin
  constructor
  · field_simp
    linarith [hx.1]
  · field_simp
    linarith [hx.2]

private theorem sum_bound {L : ℕ} {r T old ε : ℝ}
    (q : GridIndex) (x : Fin 8 → Contact) (y : Contact)
    (hx : ∀ i, |(x i).rate r (horizontalRank L q i) - Real.log (1+T)/2| < ε)
    (hy : |y.rate r (verticalRank L q) - Real.log (1+T)/2| < ε) :
    |(assembled L q r old x y).rate L q.1.1 0 -
      (old + 9 * L * (Real.log (1+T)/2))| ≤ 9 * L * ε := by
  let f (i : Fin 8) := (x i).rate r (horizontalRank L q i)
  let t := Real.log (1+T)/2
  have he : |(∑ i, f i) - 8*t| ≤ 8*ε := by
    calc
      _ = |∑ i, (f i - t)| := by simp [Finset.sum_sub_distrib]
      _ ≤ ∑ i, |f i - t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin 8, ε := Finset.sum_le_sum fun i _ => (hx i).le
      _ = _ := by simp
  have hr : (assembled L q r old x y).rate L q.1.1 0 =
      old + L * (∑ i, f i) + L * y.rate r (verticalRank L q) := by
    simp [Vertical.rate,Vertical.rank,assembled,f,rate]
  rw [hr]
  change |old + L * (∑ i, f i) + L * y.rate r (verticalRank L q) -
    (old + 9 * L * t)| ≤ _
  rw [show old + L * (∑ i, f i) + L * y.rate r (verticalRank L q) -
      (old + 9 * L * t) = L * (((∑ i, f i) - 8*t) + (y.rate r (verticalRank L q) - t)) by ring,
    abs_mul, Nat.abs_cast]
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add he hy.le))
    (Nat.cast_nonneg L)).trans ?_
  exact le_of_eq (by ring)

/-- For every sufficiently large level, the nine dyadic contacts can be
chosen at the base without knowing the height. The total nominal error
is bounded by the number of copies times the individual tolerance. -/
theorem nine_contacts {L : ℕ} (hL : 0 < L) {r T ρ : ℝ} (hr : 0 < r)
    (hT : 0 < T) (hρ : 0 < ρ) (old : ℝ) :
    ∀ᶠ h : ℕ in atTop, ∀ q : GridIndex, q.1.1 = h →
      ∃ (x : Fin 8 → Contact) (y : Contact),
        (∀ i, (x i).Good r T ρ (horizontalRank L q i)
          (gridMu h * (gridIndexPoint q i / 16)) ((gridMu h)^8)) ∧
        y.Good r T ρ (verticalRank L q) (gridMu h) ((gridMu h)^8) ∧
        (assembled L q r old x y).Nominal L h (margin L) (9 * L)
          (old + 9 * L * (Real.log (1+T)/2)) := by
  have ha : 0 < margin L := by unfold margin; positivity
  obtain ⟨η,hη,hgood⟩ := nominal_exists_dyadic ha hT hρ
  filter_upwards [Vertical.gridMu_zero.eventually (gt_mem_nhds hη)] with h hh
  intro q hq
  subst h
  have hμ := gridMu_pos q.1.1
  have choose_one {w s : ℝ} (hw : margin L ≤ w) (hw' : w + 1 / (3 * L) ≤ 1 - margin L)
      (hs : 0 ≤ s) (hs' : s ≤ gridMu q.1.1) :
      ∃ c : Contact, c.Good r T ρ w s ((gridMu q.1.1)^8) := by
    have hu : w ≤ 1 - margin L :=
      (le_add_of_nonneg_right (by positivity : 0 ≤ 1 / (3 * (L : ℝ)))).trans hw'
    obtain ⟨m,n,k,l,hc⟩ := hgood hw hu hr hs (hs'.trans hh.le)
      (show 0 < (gridMu q.1.1)^8 by positivity)
    exact ⟨⟨m,n,k,l⟩,hc⟩
  have hx (i : Fin 8) : ∃ c : Contact, c.Good r T ρ (horizontalRank L q i)
      (gridMu q.1.1 * (gridIndexPoint q i / 16)) ((gridMu q.1.1)^8) := by
    have hi : gridIndexPoint q i ∈ Icc (1/2 : ℝ) (3/4) := gridPoint_mem_Icc _ _ q.2 i
    obtain ⟨hl,hu⟩ := rank_bounds hL hi
    exact choose_one hl hu (mul_nonneg hμ.le (by linarith [hi.1]))
      (mul_le_of_le_one_right hμ.le (by linarith [hi.2]))
  choose x hxs using hx
  obtain ⟨hl,hu⟩ := rank_bounds hL (base_height q)
  obtain ⟨y,hy⟩ := choose_one hl hu hμ.le le_rfl
  refine ⟨x,y,hxs,hy,?_⟩
  obtain ⟨hb,hd,_,_,hyv,hys⟩ := hy
  refine ⟨pow_pos hb _,mul_pos hr (pow_pos hd _),hl,?_,hys.le,?_⟩
  · have hμ1 : gridMu q.1.1 ≤ 1 := by
      simpa [gridMu] using gridMu_antitone (Nat.zero_le q.1.1)
    have hpow := pow_le_one₀ hμ.le hμ1 (n := 5)
    refine le_trans ?_ hu
    simp only [Vertical.rank,assembled,verticalRank,mul_one]
    exact add_le_add_right (div_le_div_of_nonneg_right hpow (by positivity)) _
  · exact sum_bound q x y (fun i => (hxs i).2.2.2.2.1) hyv


/-- The dyadic tests and the supporting inequality hold for the same
contacts. Existence here does not assert a uniform search procedure. -/
theorem supported_contacts {L : ℕ} (hL : 0 < L) {r T ρ : ℝ} (hr : 0 < r)
    (hT : 0 < T) (hρ : 0 < ρ) (old : ℝ) :
    ∀ᶠ h : ℕ in atTop, ∀ q : GridIndex, q.1.1 = h →
      ∃ (x : Fin 8 → Contact) (y : Contact),
        (∀ i, (x i).Good r T ρ (horizontalRank L q i)
          (gridMu h * (gridIndexPoint q i / 16)) ((gridMu h)^8)) ∧
        y.Good r T ρ (verticalRank L q) (gridMu h) ((gridMu h)^8) ∧
        let v := assembled L q r old x y
        let p := fun i => (x i).price r (horizontalRank L q i)
        let s := fixedPrice v.P v.Q (v.rank L h (programTop q))
        0 < s ∧ (∀ i, 0 < p i) ∧ (∑ i, p i) + s ≤ 18 * gridMu h ∧
          ∀ b ∈ programBody,
            gridFunctional (fun i => p i / s) b ≤
              gridFunctional (fun i => p i / s) (gridSegmentPoint q (programTop q)) := by
  have ha : 0 < margin L := by unfold margin; positivity
  filter_upwards [nine_contacts hL hr hT hρ old,
    nominal_direction (B := 9 * L) (C₀ := old + 9 * L * (Real.log (1+T)/2)) ha hL]
    with h he hd
  intro q hq
  obtain ⟨x,y,hx,hy,hv⟩ := he q hq
  exact ⟨x,y,hx,hy,hd q hq _ hv (fun i => (x i).price r (horizontalRank L q i))
    (fun i => (hx i).2.2.2.2.2.le)⟩

end Contact
end Networks.Range
