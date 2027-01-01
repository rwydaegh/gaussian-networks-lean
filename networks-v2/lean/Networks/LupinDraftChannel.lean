import Networks.LupinNormalization
import Networks.LupinParameters

/-!
The draft uses two independent rational gain roots at each vertex.
These are the normalized coefficients for its physical Gaussian pair.
-/

noncomputable section

open MeasureTheory Letters.Channel Networks.CoreScore.LupinNormalization

namespace Networks.Lupin

variable {V : Type} [Fintype V] [DecidableEq V]

open CoreScore

omit [Fintype V] [DecidableEq V] in
def draftInputScale (l : Links) (p : V → DraftPower) (i : V × Bool) : ℚ :=
  l.noise * (if i.2 then (p i.1).second else (p i.1).first)

omit [Fintype V] [DecidableEq V] in
def draftNoiseScale (l : Links) (i : V × Bool) : ℚ :=
  if i.2 then 1 else l.noise

omit [Fintype V] in
def draftRawGain (incoming : V → Finset V) (l : Links) (i j : V × Bool) : ℚ :=
  match i.2, j.2 with
  | false, false =>
    if i.1 = j.1 then 1 else if j.1 ∈ incoming i.1 then l.weak * l.edge else 0
  | false, true => if i.1 = j.1 then l.weak else 0
  | true, false => if i.1 = j.1 then 1 else 0
  | true, true => if i.1 = j.1 then 1 else 0

omit [Fintype V] in
def draftGain (incoming : V → Finset V) (l : Links) (p : V → DraftPower)
    (i j : V × Bool) : ℚ :=
  match i.2, j.2 with
  | false, false =>
    if i.1 = j.1 then (p j.1).first
    else if j.1 ∈ incoming i.1 then l.weak * l.edge * (p j.1).first else 0
  | false, true => if i.1 = j.1 then l.weak * (p j.1).second else 0
  | true, false => if i.1 = j.1 then l.noise * (p j.1).first else 0
  | true, true => if i.1 = j.1 then l.noise * (p j.1).second else 0

omit [Fintype V] in
def draftChannel (incoming : V → Finset V) (l : Links) (p : V → DraftPower) :
    ScalarIC (V × Bool) :=
  ScalarIC.unit (draftGain incoming l p)

omit [Fintype V] in
theorem draftGain_scale (incoming : V → Finset V) (l : Links) (p : V → DraftPower)
    (i j : V × Bool) :
    draftRawGain incoming l i j * draftInputScale l p j =
      draftNoiseScale l i * draftGain incoming l p i j := by
  rcases i with ⟨i, _ | _⟩ <;> rcases j with ⟨j, _ | _⟩ <;> by_cases he : i = j <;>
    simp [draftRawGain, draftInputScale, draftNoiseScale, draftGain, he]
  · split <;> ring
  · ring

omit [Fintype V] [DecidableEq V] in
theorem draftInputScale_sq (l : Links) (p : V → DraftPower) (i : V × Bool) :
    (draftInputScale l p i : ℝ) ^ 2 =
      if i.2 then draftPowerB l (p i.1) else draftPowerA l (p i.1) := by
  rcases i with ⟨i, _ | _⟩ <;>
    simp [draftInputScale, draftPowerA, draftPowerB, physicalR, mul_pow]

variable {n : ℕ}

omit [Fintype V] [DecidableEq V] in
def draftWords (l : Links) (p : V → DraftPower) (x : V × Bool → Space n) :
    V × Bool → Space n :=
  fun i => (draftInputScale l p i : ℝ) • x i

def draftSignal (incoming : V → Finset V) (l : Links) (x : V × Bool → Space n)
    (i : V × Bool) : Space n :=
  ∑ j : V × Bool, (draftRawGain incoming l i j : ℝ) • x j

def draftInterference (incoming : V → Finset V) (l : Links) (x : V × Bool → Space n)
    (i : V × Bool) : Space n :=
  draftSignal incoming l x i - (draftRawGain incoming l i i : ℝ) • x i

theorem draftSignal_eq (incoming : V → Finset V) (l : Links) (p : V → DraftPower)
    (x : V × Bool → Space n) (i : V × Bool) :
    draftSignal incoming l (draftWords l p x) i =
      (draftNoiseScale l i : ℝ) • (draftChannel incoming l p).signal x i := by
  unfold draftSignal ScalarIC.signal
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [draftWords, smul_smul, ← Rat.cast_mul]
  rw [draftGain_scale]
  rfl

theorem draftInterference_eq (incoming : V → Finset V) (l : Links) (p : V → DraftPower)
    (x : V × Bool → Space n) (i : V × Bool) :
    draftInterference incoming l (draftWords l p x) i =
      (draftNoiseScale l i : ℝ) • (draftChannel incoming l p).interference x i := by
  rw [draftInterference, draftSignal_eq, ScalarIC.interference, smul_sub]
  simp only [draftWords, smul_smul, ← Rat.cast_mul]
  rw [draftGain_scale]
  rfl

/-- Both densities are those of the physical observations, with the
physical energy scaling applied to the input tuple under the prior. -/
def draftPhysicalScore (incoming : V → Finset V) (l : Links) (p : V → DraftPower)
    (ν : Measure (V × Bool → Space n)) (i : V × Bool) : ℝ :=
  noiseEntropy ν (fun x => draftSignal incoming l (draftWords l p x) i) (draftNoiseScale l i : ℝ) -
    noiseEntropy ν (fun x => draftInterference incoming l (draftWords l p x) i)
      (draftNoiseScale l i : ℝ)

theorem draftPhysicalScore_eq (incoming : V → Finset V) (l : Links) (p : V → DraftPower)
    (ν : Measure (V × Bool → Space n)) [IsProbabilityMeasure ν]
    (hp : ∀ j, Integrable (fun x => ‖x j‖ ^ 2) ν) (i : V × Bool) :
    draftPhysicalScore incoming l p ν i = (draftChannel incoming l p).score ν i := by
  let H := draftChannel incoming l p
  let s := (draftNoiseScale l i : ℝ)
  have hs : 0 < s := by
    change 0 < (draftNoiseScale l i : ℝ)
    rcases i with ⟨i, _ | _⟩
    · change 0 < (l.noise : ℝ)
      exact_mod_cast l.noise_pos
    · norm_num [draftNoiseScale]
  obtain ⟨hS, hI⟩ := signal_energy H ν hp i
  have he₁ : (fun x : V × Bool → Space n => draftSignal incoming l (draftWords l p x) i) =
      fun x => s • H.signal x i := funext (fun x => draftSignal_eq incoming l p x i)
  have he₂ : (fun x : V × Bool → Space n => draftInterference incoming l (draftWords l p x) i) =
      fun x => s • H.interference x i := funext (fun x => draftInterference_eq incoming l p x i)
  rw [draftPhysicalScore, he₁, he₂, noiseEntropy_scale ν hs (H.measurable_signal i) hS,
    noiseEntropy_scale ν hs (H.measurable_interference i) hI, ScalarIC.score]
  change Real.log (s ^ n) + _ - (Real.log (s ^ n) + _) = _
  ring

omit [Fintype V] [DecidableEq V] in
theorem draftInputScale_pos (l : Links) (p : V → DraftPower) (i : V × Bool) :
    0 < draftInputScale l p i := by
  rcases i with ⟨i, _ | _⟩
  · exact mul_pos l.noise_pos (p i).first_pos
  · exact mul_pos l.noise_pos (p i).second_pos

omit [DecidableEq V] in
theorem totalCorrelation_draftWords (l : Links) (p : V → DraftPower)
    (ν : Measure (V × Bool → Space n)) [IsProbabilityMeasure ν] :
    ScalarIC.totalCorrelation (ν.map (draftWords l p)) = ScalarIC.totalCorrelation ν :=
  totalCorrelation_scaleWords (fun i => (draftInputScale l p i : ℝ))
    (fun i => by exact_mod_cast (draftInputScale_pos l p i).ne') ν

omit [Fintype V] [DecidableEq V] in
theorem draft_energy (l : Links) (p : V → DraftPower) (ν : Measure (V × Bool → Space n))
    (i : V × Bool) :
    (∫ x, ‖draftWords l p x i‖ ^ 2 ∂ν) =
      (if i.2 then draftPowerB l (p i.1) else draftPowerA l (p i.1)) *
        ∫ x, ‖x i‖ ^ 2 ∂ν := by
  simp_rw [draftWords, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    draftInputScale_sq, integral_const_mul]

omit [Fintype V] in
theorem draftGain_dyadic (incoming : V → Finset V) (l : Links) (p : V → DraftPower)
    (hr : Exact.PosDyadic l.noise) (ht : Exact.PosDyadic l.weak) (hξ : Exact.PosDyadic l.edge)
    (ha : ∀ i, Exact.PosDyadic (p i).first) (hb : ∀ i, Exact.PosDyadic (p i).second)
    (i j : V × Bool) :
    draftGain incoming l p i j = 0 ∨ Exact.PosDyadic (draftGain incoming l p i j) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := draft_normalized_gains_dyadic l (p j.1) hr ht hξ
    (ha j.1) (hb j.1)
  rcases i with ⟨i, _ | _⟩ <;> rcases j with ⟨j, _ | _⟩ <;>
    simp only [draftGain] <;> split_ifs <;> first | exact Or.inr ‹_› | exact Or.inl rfl

omit [Fintype V] in
theorem draftGain_lt_one (incoming : V → Finset V) (l : Links) (p : V → DraftPower)
    (hl : DraftLinkWindow l) (hξ : physicalXi l ≤ 1) {x : V → ℝ} {T : ℝ}
    (hx : ∀ i, 0 < x i) (hx₁ : ∀ i, x i < 1)
    (hprice : ∀ i, DraftPriceWindow l (p i) (x i) T) (i j : V × Bool) :
    draftGain incoming l p i j < 1 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := draft_normalized_gains_lt_one l hl hξ (p j.1)
    (hx j.1) (hx₁ j.1) (hprice j.1)
  rcases i with ⟨i, _ | _⟩ <;> rcases j with ⟨j, _ | _⟩ <;>
    simp only [draftGain] <;> split_ifs <;> first | assumption | exact zero_lt_one

end Networks.Lupin
