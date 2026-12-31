import Networks.RangeSelection
import Networks.RangeSemidec
import Networks.RangeZero
import Networks.Maximal

/-! The fixed-wiring reduction for the relay range theorem, in nats. -/

noncomputable section

namespace Networks.Range

open Filter Capacity

/-- A fixed table of heights. Each semidecision procedure is represented at
unboundedly many levels, simultaneously for every gain numerator. -/
def UniversalHeight (z : ℕ → ℕ → ℝ) : Prop :=
  ∀ P : ℕ → ℕ → ℚ → Prop, REPred (fun p : ℕ × ℕ × QCode => P p.1 p.2.1 p.2.2.val) →
    ∀ H : ℕ, ∃ h ≥ H, ∀ j, z h j =
      sSup (insert 0 {x : ℝ | ∃ q : ℚ, 0 ≤ q ∧ q ≤ 1 ∧ P h j q ∧ x = (q : ℝ)})

def SegmentUpperApprox (f : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∃ g : ℕ → ℕ → ℝ → ℝ, UniformUpperApprox g ∧
    ∀ᶠ h : ℕ in atTop, ∀ j : ℕ, 0 < j → j < 2 ^ (8 * h) →
      ∀ q : ℚ, 0 ≤ q → q ≤ 1 → g h j q = f h j q

/-- Only valid gain numerators and rational heights in the unit interval
are queried. All finitely many early levels may be ignored. -/
theorem Trial.realizes (t : Trial) (hr : t.Regular) (hc : SegmentUpperApprox t.rate)
    {z : ℕ → ℕ → ℝ} (hz : UniversalHeight z) {A : ℝ} (hA : LeftCE A)
    (ha : t.response t.center < A) (N : ℕ) :
    ∃ h ≥ N, ∃ j : ℕ, 0 < j ∧ j < 2 ^ (8 * h) ∧ t.rate h j (z h j) = A := by
  obtain ⟨g,hg,hmatch⟩ := hc
  obtain ⟨M,hM⟩ := eventually_atTop.1 hmatch
  refine t.select hr ha z (fun H => ?_) N
  obtain ⟨h,hh,he⟩ := hz (fun h j q => g h j q < A)
    (semidecidable_lt_of_leftCE hA hg) (max H M)
  refine ⟨h,(le_max_left _ _).trans hh,fun j hj hj' => ?_⟩
  have hm := hM h ((le_max_right _ _).trans hh) j hj hj'
  rw [he j]
  congr 2
  ext x
  constructor
  · rintro ⟨q,hq,hq',hlt,rfl⟩
    exact ⟨q,hq,hq',(hm q hq hq') ▸ hlt,rfl⟩
  · rintro ⟨q,hq,hq',hlt,rfl⟩
    exact ⟨q,hq,hq',by rw [hm q hq hq']; exact hlt,rfl⟩

variable {ι : Type} [Fintype ι]

/-- An edge mask fixes the wiring, including the source and sink links. -/
structure Wiring (ι : Type) where
  source : ι → Prop
  internal : ι → ι → Prop
  sink : ι → Prop

def PositiveDyadic (q : ℚ) : Prop :=
  0 < q ∧ ∃ m n : ℕ, q = (m : ℚ) / 2 ^ n

def Edge (present : Prop) (q : ℚ) : Prop :=
  (present → PositiveDyadic q) ∧ (¬ present → q = 0)

def Wiring.Fits (w : Wiring ι) (H : RelayChannel ι) : Prop :=
  (∀ i, Edge (w.source i) (H.source i)) ∧
  (∀ i j, Edge (w.internal i j) (H.gain i j)) ∧
  (∀ i, Edge (w.sink i) (H.sink i))

/-- The mask stays fixed as the operating point goes to zero. At each
operating point the prescribed network values are needed only at the
selected segment tops. -/
def Wiring.RealizesGrid (w : Wiring ι) (z : ℕ → ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ t : Trial, t.response t.center < ε ∧ t.Regular ∧
    SegmentUpperApprox t.rate ∧
    ∀ᶠ h : ℕ in atTop, ∀ j : ℕ, 0 < j → j < 2 ^ (8 * h) →
      ∃ H : RelayChannel ι, w.Fits H ∧ H.capacity = t.rate h j (z h j) ∧
        H.averageCapacity = t.rate h j (z h j)

/-- For zero only the final cut is disconnected. -/
def Wiring.atRate (w : Wiring ι) (A : ℝ) : Wiring ι :=
  { w with sink := fun i => w.sink i ∧ 0 < A }

theorem Wiring.fixed_range {w : Wiring ι} {z : ℕ → ℕ → ℝ} (hz : UniversalHeight z)
    (hw : w.RealizesGrid z) (A : ℝ) (ha : 0 ≤ A) (hl : LeftCE A) :
    ∃ H : RelayChannel ι, (w.atRate A).Fits H ∧ H.capacity = A ∧
      H.averageCapacity = A ∧ H.maximalCapacity = A := by
  rcases ha.eq_or_lt with he | hp
  · subst A
    obtain ⟨_,_,_,_,ht⟩ := hw 1 one_pos
    obtain ⟨h,hh,hh'⟩ := (ht.and (eventually_ge_atTop 1)).exists
    have hj : 1 < 2 ^ (8 * h) := one_lt_pow₀ (by decide) (by omega)
    obtain ⟨H,⟨hs,hg,_⟩,_⟩ := hh 1 one_pos hj
    let B : RelayChannel ι := { H with sink := fun _ => 0 }
    obtain ⟨hc,ha'⟩ := zero_sink B (fun _ => rfl)
    refine ⟨B,⟨hs,hg,?_⟩,hc,ha',B.maximalCapacity_eq_capacity.trans hc⟩
    intro i
    exact ⟨fun h => (lt_irrefl _ h.2).elim, fun _ => rfl⟩
  · obtain ⟨t,hc,hr,hu,hphys⟩ := hw A hp
    obtain ⟨N,hN⟩ := eventually_atTop.1 hphys
    obtain ⟨h,hh,j,hj,hj',he⟩ := t.realizes hr hu hz hl hc N
    obtain ⟨H,hfits,hc',ha'⟩ := hN h hh j hj hj'
    refine ⟨H,?_,hc'.trans he,ha'.trans he,
      H.maximalCapacity_eq_capacity.trans (hc'.trans he)⟩
    simpa [Wiring.atRate, Wiring.Fits, hp] using hfits

end Networks.Range

