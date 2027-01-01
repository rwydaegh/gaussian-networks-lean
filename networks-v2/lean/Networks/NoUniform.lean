import Networks.Degree

/-! No procedure sends every increasing name of a positive finite real to a
finite description which computes even an integer upper bound for that real.
The diagonal names here are eventually constant and start with positive values.
The candidate may diverge on invalid inputs. -/
noncomputable section

namespace Networks.NoUniform

open Capacity Filter
open Nat.Partrec (Code)
open scoped Topology

/-- A program index for nondecreasing nonnegative rational lower bounds. -/
def Prints (c : Code) (x : ℝ) : Prop :=
  ∃ q : ℕ → QCode, (∀ t, c.eval t = Part.some (Encodable.encode (q t))) ∧
    (∀ t, 0 ≤ (q t).val) ∧ Monotone (fun t => ((q t).val : ℝ)) ∧
    Tendsto (fun t => ((q t).val : ℝ)) atTop (𝓝 x)

private def step (f c : Code) (t : ℕ) : ℕ :=
  (Code.evaln t f (Encodable.encode c)).getD 0 + 1

private def word (f c : Code) (t : ℕ) : QCode := (step f c t, 0, 0)

private theorem word_val (f c : Code) (t : ℕ) :
    ((word f c t).val : ℝ) = step f c t := by
  simp [word, QCode.val]

private theorem index (f : Code) :
    ∃ c : Code, ∀ t, c.eval t = Part.some (Encodable.encode (word f c t)) := by
  have he : Computable (fun p : Code × ℕ => Code.evaln p.2 f (Encodable.encode p.1)) :=
    Code.primrec_evaln.to_comp.comp ((Computable.snd.pair (Computable.const f)).pair
      (Primrec.encode.to_comp.comp Computable.fst))
  have hs : Computable (fun p : Code × ℕ => step f p.1 p.2) :=
    Primrec.nat_add.to_comp.comp (he.option_getD (Computable.const 0)) (Computable.const 1)
  have hc : Computable (fun p : Code × ℕ => Encodable.encode (word f p.1 p.2)) :=
    Primrec.encode.to_comp.comp (hs.pair (Computable.const (0,0)))
  obtain ⟨c,h⟩ := Code.fixed_point₂
    (f := fun c t => Part.some (Encodable.encode (word f c t))) hc.to₂.partrec₂
  exact ⟨c,fun t => congrFun h t⟩

private theorem step_mono (f c : Code) : Monotone (step f c) := by
  intro i j hij
  unfold step
  cases h : Code.evaln i f (Encodable.encode c) with
  | none => simp
  | some n =>
    have hj : Code.evaln j f (Encodable.encode c) = some n := Code.evaln_mono hij h
    simp [hj]

private theorem stabilizes (f c : Code) :
    ∃ x : ℕ, 0 < x ∧ ∀ᶠ t in atTop, step f c t = x := by
  by_cases h : ∃ t n, Code.evaln t f (Encodable.encode c) = some n
  · obtain ⟨t,n,ht⟩ := h
    refine ⟨n+1, Nat.succ_pos _, ?_⟩
    filter_upwards [eventually_ge_atTop t] with i hi
    have hh : Code.evaln i f (Encodable.encode c) = some n := Code.evaln_mono hi ht
    simp [step,hh]
  · refine ⟨1, Nat.zero_lt_one, Eventually.of_forall fun t => ?_⟩
    cases ht : Code.evaln t f (Encodable.encode c) with
    | none => simp [step,ht]
    | some n => exact (h ⟨t,n,ht⟩).elim

theorem no_bound :
    ¬ ∃ B : ℕ →. ℕ, Partrec B ∧ ∀ (c : Code) (x : ℝ), 0 < x → Prints c x →
      ∃ b ∈ B (Encodable.encode c), x ≤ b := by
  rintro ⟨B,hB,h⟩
  obtain ⟨f,hf⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hB)
  obtain ⟨c,hc⟩ := index f
  obtain ⟨x,hx,he⟩ := stabilizes f c
  have hp : Prints c x := by
    refine ⟨word f c,hc,fun t => ?_,fun i j hij => ?_,?_⟩
    · simp [word,QCode.val]
    · simp only [word_val]
      exact Nat.cast_le.mpr (step_mono f c hij)
    · apply (tendsto_const_nhds (x := (x : ℝ))).congr'
      filter_upwards [he] with t ht
      rw [word_val,ht]
  obtain ⟨b,hb,hxb⟩ := h c x (by exact_mod_cast hx) hp
  rw [← hf] at hb
  obtain ⟨t,ht⟩ := Code.evaln_complete.mp hb
  obtain ⟨i,hi,hi'⟩ := (he.and (eventually_ge_atTop t)).exists
  have eq : Code.evaln i f (Encodable.encode c) = some b := Code.evaln_mono hi' ht
  simp [step,eq] at hi
  exact (Nat.not_succ_le_self b) (hi.le.trans (Nat.cast_le.mp hxb))

theorem no_realizer {α : Type} [Primcodable α] (value : α → ℝ)
    (bound : α → ℕ) (hb : Computable bound) (hu : ∀ a, value a ≤ bound a) :
    ¬ ∃ build : ℕ →. α, Partrec build ∧ ∀ (c : Code) (x : ℝ), 0 < x → Prints c x →
      ∃ a ∈ build (Encodable.encode c), value a = x := by
  rintro ⟨build,hbuild,h⟩
  apply no_bound
  refine ⟨fun i => (build i).map bound,hbuild.map (hb.comp Computable.snd).to₂,?_⟩
  intro c x hx hp
  obtain ⟨a,ha,rfl⟩ := h c x hx hp
  exact ⟨bound a,Part.mem_map bound ha,hu a⟩

end Networks.NoUniform

#print axioms Networks.NoUniform.no_bound
#print axioms Networks.NoUniform.no_realizer

