import Networks.GapEligibleScaled

/-! A single finite alphabet for all gains in the encoded unit-ceiling instances. -/

noncomputable section

namespace Networks.GapSelected

open GapCore

/-- Every entry of the decoded gain table belongs to the given finite set. -/
def InPalette (P : Finset ℚ) (d : GapAugEncode.Network) : Prop :=
  let H := GapAugEncode.decodeFull d
  H.direct ∈ P ∧ (∀ v, H.source v ∈ P) ∧ (∀ v, H.sink v ∈ P) ∧
    ∀ v u, H.gain v u ∈ P

private def rawPalette (l : Links) (h : Bool → ℚ) : Finset ℚ :=
  {0, 1, h false, h true, h false / 2, h true / 2,
    l.a, l.weak * l.edge * l.a, l.weak * l.b, l.noise * l.a, l.noise * l.b}

private theorem mem_ite {P : Finset ℚ} (c : Prop) [Decidable c] {x y : ℚ}
    (hx : x ∈ P) (hy : y ∈ P) : (if c then x else y) ∈ P := by
  split <;> assumption

private theorem gate_mem (l : Links) (h : Bool → ℚ) (b : Bool) :
    h b ∈ rawPalette l h ∧ h b / 2 ∈ rawPalette l h := by
  cases b <;> simp [rawPalette]

section PhysicalGains

variable {J T : Type} [DecidableEq J] [DecidableEq T]
  (E : EdgeSet J T) (l : Links) (h : Bool → ℚ)

private theorem core_mem (i j : Users J T) : (channel E l).gain i j ∈ rawPalette l h := by
  change GapCore.gain E l i j ∈ _
  rcases i with ⟨i, _ | _⟩ <;> rcases j with ⟨j, _ | _⟩
  · simp only [GapCore.gain]
    split
    · simp [rawPalette]
    · exact mem_ite _ (by simp [rawPalette]) (by simp [rawPalette])
  · exact mem_ite _ (by simp [rawPalette]) (by simp [rawPalette])
  · exact mem_ite _ (by simp [rawPalette]) (by simp [rawPalette])
  · exact mem_ite _ (by simp [rawPalette]) (by simp [rawPalette])

private theorem main_mem (v u : Gap.Node (Users J T)) :
    Gap.gain (channel E l) (fun i => h i.2) v u ∈ rawPalette l h := by
  have hzero : (0 : ℚ) ∈ rawPalette l h := by simp [rawPalette]
  cases v <;> cases u
  case P.R i j => exact mem_ite _ (gate_mem l h i.2).1 hzero
  case E.P i j => exact mem_ite _ (gate_mem l h i.2).1 hzero
  case H.P i j => exact mem_ite _ (gate_mem l h i.2).1 hzero
  case U.E i j => exact core_mem E l h i j
  case D.H i j => exact mem_ite _ (gate_mem l h i.2).2 hzero
  case D.U i j => exact mem_ite _ (gate_mem l h i.2).2 hzero
  all_goals exact hzero

private theorem internal_mem {m p : ℕ} (focus : Users J T)
    (v u : Gap.AugNode m p (Users J T)) :
    Gap.augGain (channel E l) (fun i => h i.2) focus m p v u ∈ rawPalette l h := by
  have hzero : (0 : ℚ) ∈ rawPalette l h := by simp [rawPalette]
  have hone : (1 : ℚ) ∈ rawPalette l h := by simp [rawPalette]
  cases v <;> cases u <;> try exact hzero
  case main.first v a => cases v <;> first | exact hone | exact hzero
  case main.main v u =>
    cases v <;> cases u <;> simp only [Gap.augGain] <;> try exact main_mem E l h _ _
    case H.P i j => exact mem_ite _ hzero (main_mem E l h (.H i) (.P j))
  case main.last v a => cases v <;> exact hzero
  case main.pad v a =>
    cases v <;> try exact hzero
    case H i => exact mem_ite _ (gate_mem l h i.2).1 hzero
  case last.main a u => cases u <;> first | exact hone | exact hzero
  case pad.main a u =>
    cases u <;> try exact hzero
    case P j => exact mem_ite _ (gate_mem l h focus.2).1 hzero

end PhysicalGains

variable {L D : ℕ} (F : HardFamily L D) (a : PriceGap.Data L D) (g : Gates a F.defect)

private theorem bank_ne_zero (hL : 0 < L) (A : Ceiling) (hG : ∀ n, A.G n = 1) (e : ℕ) :
    m F A e ≠ 0 := by
  intro hm
  have hbound := GapScaled.selected_ceiling A.G A.lower (k₀ F e) hm
  rw [hG] at hbound
  have hk := (GapScaled.selected_positivity A.G A.positive A.lower (k₀_pos F hL e)).2.1
  have hp : 1 ≤ (GapScaled.userCount A.G A.lower (k₀ F e) + 1) / 2 := by omega
  have htwo : 2 ≤ GapScale.terminalGain (GapScaled.userCount A.G A.lower (k₀ F e)) := by
    simpa only [GapScale.terminalGain, pow_one] using
      Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hp
  omega

private theorem build_mem_raw (hL : 0 < L) (A : Ceiling) (hG : ∀ n, A.G n = 1) (e : ℕ) :
    InPalette (rawPalette a.links g.gain) (build F A a g e) := by
  unfold InPalette
  rw [full_relabel F A a g hL e]
  let f := (index F A a g e).symm
  have hm := bank_ne_zero F hL A hG e
  refine ⟨?_, ?_, ?_, fun v u => internal_mem (graph F A e) a.links g.gain
    (focus F A hL e) (f v) (f u)⟩
  · change (0 : ℚ) ∈ rawPalette a.links g.gain
    simp [rawPalette]
  · intro v
    change Gap.augSource (f v) ∈ rawPalette a.links g.gain
    cases f v
    case main v => cases v <;> simp [Gap.augSource, hm, rawPalette]
    all_goals simp [Gap.augSource, rawPalette]
  · intro v
    change Gap.augSink (f v) ∈ rawPalette a.links g.gain
    cases f v
    case main v => cases v <;> simp [Gap.augSink, hm, rawPalette]
    all_goals simp [Gap.augSink, rawPalette]

/-- At ceiling one, the serialized instances use a finite alphabet independent
of the input index and requested minimum size. -/
theorem fixed_palette (hL : 0 < L) :
    ∃ P : Finset ℚ, (∀ q ∈ P, DyadicGain q ∧ |q| ≤ 1) ∧
      ∀ (A : Ceiling), (∀ n, A.G n = 1) → ∀ e, InPalette P (build F A a g e) := by
  classical
  refine ⟨(rawPalette a.links g.gain).filter (fun q => DyadicGain q ∧ |q| ≤ 1),
    fun q hq => (Finset.mem_filter.mp hq).2, ?_⟩
  intro A hG e
  obtain ⟨md, ms, mt, mg⟩ := build_mem_raw F a g hL A hG e
  obtain ⟨_, hb, _, dd, ds, dt, dg⟩ := build_eligible F A a g hL e
  rw [hG] at hb
  obtain ⟨bd, bs, bt, bg⟩ := hb
  exact ⟨Finset.mem_filter.mpr ⟨md, dd, bd⟩,
    fun v => Finset.mem_filter.mpr ⟨ms v, ds v, bs v⟩,
    fun v => Finset.mem_filter.mpr ⟨mt v, dt v, bt v⟩,
    fun v u => Finset.mem_filter.mpr ⟨mg v u, dg v u, bg v u⟩⟩

end Networks.GapSelected

#print axioms Networks.GapSelected.fixed_palette
