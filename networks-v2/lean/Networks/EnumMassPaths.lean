import Networks.EnumMass
import Networks.EnumPaths

/-! The finite arithmetic sum attached to a valid certificate is exactly
the probability of its covered trajectories for any compatible message alphabet. -/

noncomputable section
namespace Networks.Enum

open Letters.Channel MeasureTheory ProbabilityTheory

variable {ι : Type} [Fintype ι] {n N : ℕ}

theorem measurable_inside (p : Path ι n) (c : RelayCode ι n) :
    MeasurableSet {w : c.Sample | Inside p w} := by
  have he : {w : c.Sample | Inside p w} =
      ⋂ i, ⋂ t, {w : c.Sample | noise w i t ∈ Set.Ico (p.lo i t : ℝ) (p.hi i t : ℝ)} := by
    ext w
    simp [Inside]
  rw [he]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun t => ?_
  have hm := (EuclideanSpace.proj t : Space n →L[ℝ] ℝ).measurable
  cases i with
  | none => exact (hm.comp measurable_snd) measurableSet_Ico
  | some i =>
    exact (hm.comp ((measurable_pi_apply i).comp measurable_fst.snd)) measurableSet_Ico

theorem measurable_covered (p : Fin N → Path ι n) (c : RelayCode ι n) (e : c.M → ℕ) :
    MeasurableSet {w : c.Sample | Covered p e w} := by
  have he : {w : c.Sample | Covered p e w} =
      ⋃ a, {w : c.Sample | e w.1.1 = (p a).msg ∧ Inside (p a) w} := by
    ext w
    simp [Covered]
  rw [he]
  exact MeasurableSet.iUnion fun a =>
    (measurableSet_eq_fun ((measurable_of_finite e).comp measurable_fst.fst)
      measurable_const).inter (measurable_inside (p a) c)


theorem path_mass (p : Path ι n) (c : RelayCode ι n) (a : c.M) :
    c.law.real {w : c.Sample | w.1.1 = a ∧ Inside p w} =
      (∏ i : Option ι, ∏ t : Fin n, (gaussianReal 0 1).real
        (Set.Ico (p.lo i t : ℝ) (p.hi i t : ℝ))) / Fintype.card c.M := by
  have he (w : c.Sample) (i : Option ι) (t : Fin n) : noise w i t = i.elim w.2 w.1.2 t := by
    cases i <;> rfl
  simp only [Inside, he]
  exact sampleRect_real c a (s := fun i t => Set.Ico (p.lo i t : ℝ) (p.hi i t : ℝ))
    (fun _ _ => measurableSet_Ico)

theorem covered_mass {H : FullRelayChannel ι} {m : ℕ} {p : Fin N → Path ι n}
    (v : Valid H m p) (c : RelayCode ι n) (e : c.M ≃ Fin m) :
    c.law.real {w : c.Sample | Covered p (fun x => (e x).val) w} = mass m p := by
  let msg (a : Fin N) := e.symm ⟨(p a).msg, v.msg a⟩
  let T (a : Fin N) := {w : c.Sample | w.1.1 = msg a ∧ Inside (p a) w}
  have He (x : c.M) (a : Fin N) : (e x).val = (p a).msg ↔ x = msg a :=
    (Fin.ext_iff (a := e x) (b := ⟨(p a).msg, v.msg a⟩)).symm.trans e.eq_symm_apply.symm
  have hu : {w : c.Sample | Covered p (fun x => (e x).val) w} = ⋃ a, T a := by
    ext w
    simp only [Set.mem_ofPred_eq, Covered, Set.mem_iUnion, T, He]
  have hm (a : Fin N) : MeasurableSet (T a) :=
    (measurableSet_eq_fun measurable_fst.fst measurable_const).inter (measurable_inside (p a) c)
  have hd : Pairwise (fun a b => Disjoint (T a) (T b)) := by
    intro a b hab
    refine Set.disjoint_left.mpr fun w hwa hwb => ?_
    have he : (p a).msg = (p b).msg := ((He w.1.1 a).mpr hwa.1).symm.trans ((He w.1.1 b).mpr hwb.1)
    obtain ⟨i,t,h | h⟩ := v.disjoint a b hab he
    · exact (not_lt_of_ge ((Rat.cast_le.mpr h).trans (hwb.2 i t).1)) (hwa.2 i t).2
    · exact (not_lt_of_ge ((Rat.cast_le.mpr h).trans (hwa.2 i t).1)) (hwb.2 i t).2
  have hc : Fintype.card c.M = m := (Fintype.card_congr e).trans (Fintype.card_fin m)
  rw [hu, measureReal_iUnion_fintype hd hm, mass, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← hc]
  exact path_mass (p a) c (msg a)

end Networks.Enum
