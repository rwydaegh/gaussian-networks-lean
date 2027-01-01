import Networks.RelayModel

/-! Compactness gives a single positive tolerance for all label pairs. -/

noncomputable section

namespace Networks.Enum

variable {S D J : Type} [TopologicalSpace S] [TopologicalSpace D] [DiscreteTopology D]
    [Finite J]

/-- On a compact set of trajectories, distinct discrete labels that are
determined by the same observation coordinates are uniformly separated.
The list of coordinates may be empty. -/
theorem compact_separate {K : Set S} (hK : IsCompact K)
    (f : S → D) (hf : ContinuousOn f K)
    (z : S → J → ℝ) (hz : ∀ j, ContinuousOn (fun x => z x j) K)
    (hdet : ∀ x ∈ K, ∀ y ∈ K, (∀ j, z x j = z y j) → f x = f y) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ K, ∀ y ∈ K, f x ≠ f y → ∃ j, δ < |z x j - z y j| := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : Fintype J := Fintype.ofFinite J
  let B : Set (K × K) := {p | f p.1.val ≠ f p.2.val}
  have hB : IsCompact B := by
    have hc : Continuous (fun p : K × K => (f p.1.val, f p.2.val)) :=
      (hf.domRestrict.comp continuous_fst).prodMk (hf.domRestrict.comp continuous_snd)
    exact ((isClosed_discrete (s := {p : D × D | p.1 ≠ p.2})).preimage hc).isCompact
  have hc : Continuous (fun x : K => z x.val) :=
    continuous_pi fun j => (hz j).domRestrict
  have hd : Continuous (fun p : K × K => ‖z p.1.val - z p.2.val‖) :=
    ((hc.comp continuous_fst).sub (hc.comp continuous_snd)).norm
  have hp (p : K × K) (h : p ∈ B) : 0 < ‖z p.1.val - z p.2.val‖ := by
    apply norm_pos_iff.mpr
    intro he
    exact h (hdet _ p.1.property _ p.2.property (congrFun (sub_eq_zero.mp he)))
  obtain ⟨r, hr, hle⟩ := hB.exists_forall_le' hd.continuousOn hp
  refine ⟨r / 2, by positivity, ?_⟩
  intro x hx y hy hne
  have ha : r ≤ ‖z x - z y‖ := hle (⟨x,hx⟩,⟨y,hy⟩) hne
  by_contra! hcon
  have hu : ‖z x - z y‖ ≤ r / 2 :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using hcon j
  linarith

/-- A common positive lower bound for a finite collection of margins, including
the empty collection. -/
theorem finite_margin {I : Type} [Finite I] (d : I → ℝ) (hd : ∀ i, 0 < d i) :
    ∃ r : ℝ, 0 < r ∧ ∀ i, r ≤ d i := by
  obtain ⟨r, hr, h⟩ := (Set.finite_range d).isCompact.exists_forall_le'
    continuousOn_id (a := 0) (by rintro _ ⟨i, rfl⟩; exact hd i)
  exact ⟨r, hr, fun i => h _ (Set.mem_range_self i)⟩

/-- Choose coordinates backwards in time. Rounding the current symbol must
preserve every later relay label and the final decoded message. Each later
precision has already been fixed when its separation enters the minimum. -/
theorem pick_precision {n : ℕ} (d : Fin n → ℕ → ℝ) (hd : ∀ t k, 0 < d t k)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ k : Fin n → ℕ, ∀ s, 1 / ((k s : ℝ) + 1) < δ ∧
      ∀ t, s < t → 1 / ((k s : ℝ) + 1) < d t (k t) := by
  induction n with
  | zero => exact ⟨Fin.elim0, fun s => Fin.elim0 s⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih (fun t => d t.succ) (fun t => hd t.succ)
    obtain ⟨r, hr, hle⟩ :=
      finite_margin (fun t => d t.succ (k t)) (fun t => hd t.succ _)
    obtain ⟨a, ha⟩ := exists_nat_one_div_lt (lt_min hδ hr)
    refine ⟨Fin.cons a k, ?_⟩
    intro s
    refine Fin.cases ?_ (fun u => ?_) s
    · simp only [Fin.cons_zero]
      refine ⟨ha.trans_le (min_le_left _ _), ?_⟩
      intro t
      refine Fin.cases (by simp) (fun v _ => ?_) t
      rw [Fin.cons_succ]
      exact ha.trans_le ((min_le_right _ _).trans (hle v))
    · rw [Fin.cons_succ]
      refine ⟨(hk u).1, ?_⟩
      intro t
      refine Fin.cases (by simp) (fun v huv => ?_) t
      rw [Fin.cons_succ]
      exact (hk u).2 v (Fin.succ_lt_succ_iff.mp huv)

end Networks.Enum
