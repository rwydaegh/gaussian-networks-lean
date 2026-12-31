import Networks.CoreScore

/-!
The operational lower bound for scalar pairs. Each exact finite projection
assignment is used at its own rank fraction. Passing to the limiting readout
requires neither a computable approximation modulus nor a uniform code length.
-/

noncomputable section

namespace Networks.CoreScore

open Filter Expansion Expansion.Projection
open scoped Topology

variable {I J T : Type} [Fintype J] [Fintype T] [LinearOrder T] (G : Layout I J T)

/-- Lower witnesses on the original, unexpanded graph. -/
def Approaches (u : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ v : ℝ, 0 < v ∧ v < 1 ∧ |v - u| < ε ∧
    ∃ d : ℕ, 0 < d ∧ ∃ Y : I ⊕ T → Assignment (Fin d),
      (∀ i, rank (Y (.inl i)) = 1 / Fintype.card T) ∧
      (∀ t, rank (Y (.inr t)) = v / Fintype.card T) ∧
      (∀ e ∈ G.edges, overlap (Y e.1) (Y e.2) = 0)

/-- Only the finite-dimensional coding statement is needed. Distinct
witnesses may use different inner block lengths. -/
def OrthogonalCoding : Prop :=
  ∀ (v : ℝ), 0 < v → v < 1 → ∀ (d : ℕ), 0 < d →
    ∀ X : Vertex J T → Assignment (Fin d),
      (∀ c, rank (X (.inl c)) = 1 / Fintype.card T) →
      (∀ t, rank (X (.inr t)) = v / Fintype.card T) →
      (∀ e ∈ Expansion.edges G.p G.edges, overlap (X e.1) (X e.2) = 0) →
      ∀ (l : Links) (a b : Split), target v a b ∈ (channel G l a b).region

private theorem rate_continuous (p : Split) {x : ℝ} (hx : 0 < x) (hx1 : x < 1) (i : Bool) :
    ContinuousAt (fun y => rate p y i) x := by
  have ha := p.pos
  have hb := sub_pos.mpr p.lt_one
  have hy := sub_pos.mpr hx1
  cases i <;> simp only [rate] <;> fun_prop (disch := positivity)

omit [LinearOrder T] in
theorem target_continuous (hN : 1 < Fintype.card T) {u : ℝ} (hu : 0 < u) (hu1 : u < 1)
    (a b : Split) (i : Sender J T) : ContinuousAt (fun v => target v a b i) u := by
  have hn : (1 : ℝ) < Fintype.card T := by exact_mod_cast hN
  have hp := zero_lt_one.trans hn
  have hx := div_pos hu hp
  have hx1 := (div_lt_one hp).mpr (hu1.trans hn)
  unfold target
  dsimp only
  split
  · exact continuousAt_const
  · exact (rate_continuous b hx hx1 _).comp (f := fun v : ℝ => v / (Fintype.card T : ℝ))
      (continuousAt_id.div_const (Fintype.card T : ℝ))

/-- Lift the exact projections by replication, invoke the finite coding
statement, and pass to the common length region at u. -/
theorem achievable_of_approaches (hN : 1 < Fintype.card T) {u : ℝ} (hu : 0 < u)
    (hu1 : u < 1) (ha : Approaches G u) (ho : OrthogonalCoding G)
    (l : Links) (a b : Split) : target u a b ∈ (channel G l a b).region := by
  have : Nonempty T := Fintype.card_pos_iff.mp (by omega)
  refine ⟨fun i => (target_bounds hN hu hu1 a b i).1.le, ?_⟩
  intro ε hε N
  have hsmall : ∀ᶠ v in 𝓝 u, ∀ i : Sender J T, target u a b i - ε/2 < target v a b i := by
    refine eventually_all.mpr fun i => ?_
    exact (target_continuous hN hu hu1 a b i).eventually
      (lt_mem_nhds (sub_lt_self _ (half_pos hε)))
  obtain ⟨δ,hδ,hdist⟩ := Metric.eventually_nhds_iff.mp hsmall
  obtain ⟨v,hv,hv1,hvu,d,hd,Y,hcore,hread,hzero⟩ := ha δ hδ
  obtain ⟨X,hc,hr,hz,_⟩ := pressure_witness G.p G.edges Y hcore hread hzero
  obtain ⟨n,hn,hle,w,hpow,hR,herr⟩ := (ho v hv hv1 d hd X hc hr hz l a b).2
    (ε/2) (half_pos hε) N
  refine ⟨n,hn,hle,w,hpow,?_,herr.trans (half_le_self hε.le)⟩
  intro i
  have hi := hdist (show dist v u < δ by rwa [Real.dist_eq]) i
  exact le_trans (by linarith only [hi]) (hR i)



section ProjectedCodes

open scoped Matrix

open Letters Letters.Channel Letters.Operational MeasureTheory ProbabilityTheory

variable {d B : ℕ}

def slice (t : Fin B) : Space (d * B) →ₗ[ℝ] (Fin d → ℝ) where
  toFun x := fun i => x (finProdFinEquiv (i,t))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Apply the same d-dimensional orthogonal projector to each word block. -/
def project (P : Assignment (Fin d)) (t : Fin B) :
    Space (d * B) →ₗ[ℝ] (Fin d → ℝ) :=
  P.val.toLin'.comp (slice t)

/-- A code on the projection range uses only these samples at the decoder.
Every transmitted word lies in this range, separately on each block. -/
def OnRange (P : Assignment (Fin d)) (c : User (d * B)) : Prop :=
  (∀ m t, project P t (c.X m) = slice t (c.X m)) ∧
  ∀ y z, (∀ t, project (B := B) P t y = project P t z) → c.decode y = c.decode z

/-- Coordinates for a repeated projection, with white noise preserved by
the decoder and exact cancellation on its orthogonal complement. -/
def ProjectionCoordinates : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ P : Assignment (Fin d),
    ∃ r : ℕ, rank P = (r : ℝ)/d ∧ ∀ B : ℕ,
    ∃ E : Space (r * B) →ₗᵢ[ℝ] Space (d * B),
    ∃ D : Space (d * B) →ₗ[ℝ] Space (r * B),
      (∀ x, D (E x) = x) ∧ MeasurePreserving D (stdGaussian _) (stdGaussian _) ∧
      (∀ x t, project P t (E x) = slice t (E x)) ∧
      ∀ y z, (∀ t, project (B := B) P t y = project P t z) → D y = D z

def isolatedError {n : ℕ} (g : ℝ) (c : User n) : ℝ :=
  ((Fano.uniform c.M).prod (stdGaussian (Space n))).real
    {w | c.decode (g • c.X w.1 + w.2) ≠ w.1}

def isolatedRate (g x : ℝ) := x * Real.log (1 + g ^ 2 / x) / 2

/-- The outstanding point-to-point coding statement. A fixed subspace
can be used over all sufficiently many repetitions of the same block.
The scalar gain is rational and the block energy ceiling is one per use. -/
def SingleProjectionCoding : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (P : Assignment (Fin d)) (g : ℚ) (ε : ℝ), 0 < ε →
    ∀ᶠ B : ℕ in atTop, ∃ c : User (d * B), c.energy 1 ∧ OnRange P c ∧
      isolatedRate g (rank P) - ε ≤ c.rate ∧ isolatedError g c ≤ ε

private theorem project_zero {P Q : Assignment (Fin d)} (hz : P.val * Q.val = 0)
    {c : User (d * B)} (hc : OnRange Q c) (m : c.M) (t : Fin B) :
    project P t (c.X m) = 0 := by
  change P.val *ᵥ (slice t (c.X m)) = 0
  rw [← hc.1 m t]
  change P.val *ᵥ (Q.val *ᵥ (slice t (c.X m))) = 0
  rw [Matrix.mulVec_mulVec, hz, Matrix.zero_mulVec]

variable {ι : Type} [Fintype ι] (H : ScalarIC ι) (P : ι → Assignment (Fin d))
  (c : ι → User (d * B))

private theorem decode_eq (hz : ∀ i j, i ≠ j → H.gain i j ≠ 0 → (P i).val * (P j).val = 0)
    (hc : ∀ i, OnRange (P i) (c i)) (i : ι) (w : ScalarIC.Sample c) :
    (c i).decode (H.received c i w) =
    (c i).decode ((H.gain i i : ℝ) • (c i).X (w.1 i) + w.2 i) := by
  classical
  refine (hc i).2 _ _ fun t => ?_
  rw [ScalarIC.received, ScalarIC.signal, map_add, map_add, map_sum]
  congr 1
  apply Finset.sum_eq_single i
  · intro j _ hji
    by_cases h : H.gain i j = 0
    · simp [h]
    rw [map_smul, project_zero (hz i j (Ne.symm hji) h) (hc j), smul_zero]
  · simp

theorem projected_error (hz : ∀ i j, i ≠ j → H.gain i j ≠ 0 → (P i).val * (P j).val = 0)
    (hc : ∀ i, OnRange (P i) (c i)) :
    H.jointError c ≤ ∑ i, isolatedError (H.gain i i) (c i) := by
  let bad (i : ι) := {w : (c i).M × Space (d * B) |
    (c i).decode ((H.gain i i : ℝ) • (c i).X w.1 + w.2) ≠ w.1}
  have hm (i : ι) : MeasurableSet (bad i) := by
    have hx : Measurable (c i).X := measurable_of_finite _
    have hd := (c i).measurable_decode
    exact (measurableSet_eq_fun (hd.comp (by fun_prop)) measurable_fst).compl
  let f (i : ι) := fun w : ScalarIC.Sample c => (w.1 i, w.2 i)
  have he (i : ι) : MeasurePreserving (f i) (ScalarIC.law c)
      ((Fano.uniform (c i).M).prod (stdGaussian (Space (d*B)))) :=
    (measurePreserving_eval _ i).prod (measurePreserving_eval _ i)
  have hsub : {w | ∃ i, (c i).decode (H.received c i w) ≠ w.1 i} ⊆
      ⋃ i, (f i) ⁻¹' bad i := by
    rintro w ⟨i,hi⟩
    rw [decode_eq H P c hz hc i w] at hi
    exact Set.mem_iUnion.mpr ⟨i,hi⟩
  refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans_eq ?_)
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg ENNReal.toReal ((he i).measure_preimage (hm i).nullMeasurableSet)

/-- The many-user coding problem reduces to separate scalar projected
codes at the same repetition count. -/
theorem projected_region (hp : SingleProjectionCoding) (hd : 0 < d)
    (hunit : ∀ i, H.power i = 1)
    (hz : ∀ i j, i ≠ j → H.gain i j ≠ 0 → (P i).val * (P j).val = 0)
    (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hrate : ∀ i, r i = isolatedRate (H.gain i i) (rank (P i))) :
    r ∈ H.region := by
  refine ⟨hr, ?_⟩
  intro ε hε N
  let δ := ε / (Fintype.card ι + 1 : ℝ)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hlim : (Fintype.card ι : ℝ) * δ + δ = ε := by
    rw [← add_one_mul, show δ = _ from rfl, mul_div_cancel₀ _ (by positivity)]
  have he : δ ≤ ε := by
    rw [← hlim]
    exact le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hδ.le)
  have hall := eventually_all.mpr (fun i => hp d hd (P i) (H.gain i i) δ hδ)
  obtain ⟨B,hB,hc⟩ := ((eventually_ge_atTop (N+1)).and hall).exists
  choose u hu withCode using hc
  refine ⟨d*B, Nat.mul_pos hd (by omega),
    le_trans (show N ≤ B by omega) (Nat.le_mul_of_pos_left B hd), u, ?_, ?_, ?_⟩
  · intro i
    rw [hunit, Rat.cast_one]
    exact hu i
  · intro i
    rw [hrate]
    exact (sub_le_sub_left he _).trans (withCode i).2.1
  · refine (projected_error H P u hz (fun i => (withCode i).1)).trans ?_
    have hb := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (withCode i).2.2)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hb
    exact hb.trans ((le_add_of_nonneg_right hδ.le).trans_eq hlim)

private theorem product_zero {P Q : Assignment (Fin d)} (hd : 0 < d)
    (hz : overlap P Q = 0) : Q.val * P.val = 0 := by
  have hr : overlap Q P = 0 := by
    unfold overlap Capacity.Edge.tau at *
    rw [Matrix.trace_mul_comm]
    exact hz
  let M := Q.val * P.val
  have he : (∑ i, ∑ j, (M j i)^2) / (d : ℝ) = 0 := by
    rw [overlap_eq] at hr
    simpa only [M, Capacity.Edge.sqNorm, Capacity.Edge.tau, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.transpose_apply, ← pow_two, Fintype.card_fin] using hr
  have hs := (div_eq_zero_iff.mp he).resolve_right (by positivity)
  have hc := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg (M j i)))).mp hs
  ext j i
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => sq_nonneg (M j i))).mp (hc i (Finset.mem_univ _)) j (Finset.mem_univ _))

private def direction (X : Vertex J T → Assignment (Fin d))
    (i : Vertex J T × Bool) : Assignment (Fin d) :=
  if i.2 then ⟨1 - (X i.1).val, Capacity.Edge.complement_projection _ (X i.1).property⟩
  else X i.1

private theorem aligned {X : Vertex J T → Assignment (Fin d)} (hd : 0 < d)
    (hz : ∀ e ∈ Expansion.edges G.p G.edges, overlap (X e.1) (X e.2) = 0)
    (l : Links) (a b : Split) (i j : Vertex J T × Bool) (hne : i ≠ j)
    (hg : coefficient G l a b i j ≠ 0) :
    (direction X i).val * (direction X j).val = 0 := by
  classical
  rcases i with ⟨i, _ | _⟩ <;> rcases j with ⟨j, _ | _⟩
  · have h : i ≠ j := by rintro rfl; exact hne rfl
    have hij : (j,i) ∈ Expansion.edges G.p G.edges := by
      by_contra ht
      exact hg (by simp [coefficient,h,ht])
    simp only [direction, Bool.false_eq_true, ↓reduceIte]
    exact product_zero (P := X j) (Q := X i) hd (hz (j,i) hij)
  · by_cases h : i = j
    · subst j
      simp [direction, mul_sub, (X i).property.2]
    · exact (hg (by simp [coefficient,h])).elim
  · by_cases h : i = j
    · subst j
      simp [direction, sub_mul, (X i).property.2]
    · exact (hg (by simp [coefficient,h])).elim
  · have h : i ≠ j := by rintro rfl; exact hne rfl
    exact (hg (by simp [coefficient,h])).elim

private theorem complement_rank (hd : 0 < d) (P : Assignment (Fin d)) :
    rank (⟨1 - P.val, Capacity.Edge.complement_projection _ P.property⟩ : Assignment (Fin d)) =
      1 - rank P := by
  simp only [rank,Capacity.Edge.tau,Matrix.trace_sub,Matrix.trace_one,Fintype.card_fin,
    sub_div,div_self (by positivity : (d : ℝ) ≠ 0)]

private theorem direct_rates (hd : 0 < d) (v : ℝ) (X : Vertex J T → Assignment (Fin d))
    (hc : ∀ c, rank (X (.inl c)) = 1 / Fintype.card T)
    (hr : ∀ t, rank (X (.inr t)) = v / Fintype.card T)
    (l : Links) (a b : Split) (i : Vertex J T × Bool) :
    target v a b (Fintype.equivFin (Vertex J T × Bool) i) =
    isolatedRate (coefficient G l a b i i) (rank (direction X i)) := by
  have he (p : Split) : (p.t : ℝ)^2 = 1 - (p.a : ℝ) := by
    exact_mod_cast (show p.t^2 = 1 - p.a by unfold Split.a; linarith only [p.circle])
  rcases i with ⟨i | t, _ | _⟩ <;>
    simp [target,coefficient,direction,split,rate,isolatedRate,complement_rank hd,
      hc,hr,he,Split.a]

/-- The projections themselves suffice to eliminate all off-diagonal
signals. The only coding input concerns one user and one projected AWGN link. -/
theorem orthogonalCoding_of_single (hN : 1 < Fintype.card T)
    (hp : SingleProjectionCoding) : OrthogonalCoding G := by
  intro v hv hv1 d hd X hc hr hz l a b
  let e := (Fintype.equivFin (Vertex J T × Bool)).symm
  let P := fun i => direction X (e i)
  apply projected_region (channel G l a b) P hp hd (fun _ => rfl) _
    (target v a b) (fun i => (target_bounds hN hv hv1 a b i).1.le)
  · intro i
    have h := direct_rates G hd v X hc hr l a b (e i)
    rw [show Fintype.equivFin (Vertex J T × Bool) (e i) = i from e.symm_apply_apply i] at h
    exact h
  · intro i j hne hg
    exact aligned G hd hz l a b (e i) (e j) (e.injective.ne hne) hg

/-- At every limit point of exact graph assignments, the entire target
vector is jointly achievable under the point-to-point coding hypothesis. -/
theorem achievable_of_single (hN : 1 < Fintype.card T) {u : ℝ} (hu : 0 < u)
    (hu1 : u < 1) (ha : Approaches G u) (hp : SingleProjectionCoding)
    (l : Links) (a b : Split) : target u a b ∈ (channel G l a b).region :=
  achievable_of_approaches G hN hu hu1 ha (orthogonalCoding_of_single G hN hp) l a b

end ProjectedCodes
end Networks.CoreScore
