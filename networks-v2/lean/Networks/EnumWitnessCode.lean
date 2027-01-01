import Networks.EnumPaths
import Networks.EnumClipTable
import Networks.EnumWitnessHistory

/-!
A finite family of paths determines a legal relay code. Tests at a
receiver use noise intervals translated by the signal on the proposed
path. Two applicable paths must prescribe the same current action.
-/

noncomputable section

namespace Networks.Enum.Witness

open Letters.Channel MeasureTheory

variable {ι : Type} [Fintype ι] {n N m : ℕ} {H : FullRelayChannel ι}
    {p : Fin N → Path ι n}

def window (H : FullRelayChannel ι) (i : Option ι) (p : Fin N → Path ι n)
    (a : Fin N) (t : Fin n) : Set ℝ :=
  Set.Ico ((mean H (p a) i t : ℝ) + (p a).lo i t)
    ((mean H (p a) i t : ℝ) + (p a).hi i t)

theorem no_sep {a b : Fin N} {i : Option ι} {t : Fin n} {x : ℝ}
    (ha : x ∈ window H i p a t) (hb : x ∈ window H i p b t) :
    ¬ Sep H (p a) (p b) i t := by
  rintro (h | h)
  · exact (not_le_of_gt (ha.2.trans_le (show (mean H (p a) i t : ℝ) + (p a).hi i t ≤
      (mean H (p b) i t : ℝ) + (p b).lo i t by exact_mod_cast h))) hb.1
  · exact (not_le_of_gt (hb.2.trans_le (show (mean H (p b) i t : ℝ) + (p b).hi i t ≤
      (mean H (p a) i t : ℝ) + (p a).lo i t by exact_mod_cast h))) ha.1

def signalWord (p : Path ι n) (i : Option ι) : Space n := realWord (p.sent i)

omit [Fintype ι] in
theorem signalWord_apply (p : Path ι n) (i : Option ι) (t : Fin n) :
    signalWord p i t = (p.sent i t : ℝ) := rfl

theorem signalWord_energy (v : Valid H m p) (a : Fin N) (i : Option ι) :
    ‖signalWord (p a) i‖ ^ 2 ≤ (n : ℝ) := by
  simp only [Space, EuclideanSpace.real_norm_sq_eq, signalWord_apply]
  exact_mod_cast v.energy a i

def sourceWord (p : Fin N → Path ι n) (u : Fin m) : Space n :=
  clip (selectValue (fun a => {x : Fin m | x.val = (p a).msg})
    (fun a => signalWord (p a) none) 0 u)

def action (H : FullRelayChannel ι) (p : Fin N → Path ι n) (i : ι) (y : Space n) : Space n :=
  clip (historyWord (window H (some i) p) (fun a => signalWord (p a) (some i)) y)

def code (v : Valid H m p) : RelayCode ι n where
  M := Fin m
  nonempty := ⟨⟨0, v.pos⟩⟩
  send := sourceWord p
  relay := action H p
  measurable_relay _ := (clip_measurable n).comp
    (measurable_historyWord _ (fun _ _ => measurableSet_Ico))
  strict _ := clip_strict (historyWord_strict _ _)
  decode := selectValue (tests (window H none p) (fun _ => True))
    (fun a => ⟨(p a).msg, v.msg a⟩) ⟨0, v.pos⟩
  measurable_decode := measurable_selectValue _ _
    (measurable_tests _ (fun _ _ => measurableSet_Ico))

theorem code_peak (v : Valid H m p) : (code v).peak :=
  ⟨fun _ => clip_peak _, fun _ _ => clip_peak _⟩

theorem code_send (v : Valid H m p) {u : Fin m} {a : Fin N}
    (hu : u.val = (p a).msg) :
    (code v).send u = signalWord (p a) none := by
  change sourceWord p u = _
  unfold sourceWord
  refine Eq.trans (congrArg clip (selectValue_eq _ (p := a) (x := u) hu ?_))
    (clip_eq (signalWord_energy v a none))
  intro b hb
  ext t
  exact congrArg (fun r : ℚ => (r : ℝ)) (v.source b a (Eq.trans (Eq.symm hb) hu) t)

theorem code_relay (v : Valid H m p) {a : Fin N} {i : ι} {y : Space n}
    (hy : ∀ s, y s ∈ window H (some i) p a s) :
    (code v).relay i y = signalWord (p a) (some i) := by
  refine clip_historyWord_eq (v := fun b => signalWord (p b) (some i)) hy ?_
    (signalWord_energy v a (some i))
  intro t b hb
  apply congrArg (fun r : ℚ => (r : ℝ))
  by_contra h
  obtain ⟨s, hs, hsep⟩ := v.relay b a i t h
  exact no_sep (hb s hs) (hy s) hsep

theorem code_decode (v : Valid H m p) {a : Fin N} {y : Space n} {u : Fin m}
    (hu : u.val = (p a).msg) (hy : ∀ s, y s ∈ window H none p a s) :
    (code v).decode y = u := by
  let val : Fin N → Fin m := fun b => ⟨(p b).msg, v.msg b⟩
  refine Eq.trans (selectValue_eq (T := tests (window H none p) (fun _ => True))
    (v := val) ⟨0, v.pos⟩ (p := a) (x := y) (fun s _ => hy s) ?_)
    (Fin.ext hu.symm)
  intro b hb
  apply Fin.ext
  change (p b).msg = (p a).msg
  by_contra h
  obtain ⟨s, hsep⟩ := v.sink b a h
  exact no_sep (hb s trivial) (hy s) hsep

end Networks.Enum.Witness
