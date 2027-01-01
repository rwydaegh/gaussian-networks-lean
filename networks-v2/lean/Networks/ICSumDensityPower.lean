import Networks.ICSumBase
import Mathlib.Topology.Instances.Real.Lemmas

/-!
For finite independent senders there are rational words in every neighborhood
of an admissible code, with strict slack in each unit energy budget.
-/
noncomputable section

namespace Networks.ICSum

open Letters Letters.Channel Letters.Operational Set Filter MeasureTheory
open scoped Topology

variable {ι : Type} {n : ℕ} (u : ι → User n)

abbrev Encoder := (i : ι) → (u i).M → Space n

private def cost (X : Encoder u) (i : ι) :=
  ∫ m, ‖X i m‖ ^ 2 ∂Fano.uniform (u i).M

private theorem cost_continuous (i : ι) : Continuous (fun X => cost u X i) := by
  have he (X : Encoder u) : cost u X i =
      ∑ m, (Fano.uniform (u i).M).real {m} • ‖X i m‖ ^ 2 :=
    integral_fintype Integrable.of_finite
  simp_rw [he]
  fun_prop

private theorem rational_near (X : Encoder u) {W : Set (Encoder u)} (hw : W ∈ 𝓝 X) :
    ∃ Y ∈ W, ∀ i m t, ∃ q : ℚ, Y i m t = (q : ℝ) := by
  choose q _ _ hq using Real.exists_seq_rat_strictMono_tendsto
  let Y (j : ℕ) : Encoder u := fun i m => WithLp.toLp 2 fun t => (q (X i m t) j : ℝ)
  have ht : Tendsto Y atTop (𝓝 X) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun m => ?_
    have h : Tendsto (fun j t => (q (X i m t) j : ℝ)) atTop (𝓝 (X i m).ofLp) :=
      tendsto_pi_nhds.mpr fun t => hq _
    exact (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).continuousAt.tendsto.comp h
  obtain ⟨j,hj⟩ := (ht.eventually hw).exists
  exact ⟨Y j,hj,fun i m t => ⟨q (X i m t) j,rfl⟩⟩

private theorem contract (X : Encoder u) (W : Set (Encoder u)) (hw : W ∈ 𝓝 X) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ W ∈ 𝓝 (t • X) := by
  have ht : Tendsto (fun t : ℝ => t • X) (𝓝[<] 1) (𝓝 X) := by
    have hc : Continuous (fun t : ℝ => t • X) := by fun_prop
    simpa only [one_smul] using (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
  have h : ∀ᶠ t : ℝ in 𝓝[<] 1, 0 < t ∧ t < 1 ∧ W ∈ 𝓝 (t • X) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (show (0:ℝ) < 1 by norm_num)),
      self_mem_nhdsWithin, ht.eventually (interior_mem_nhds.mpr hw)] with t h₁ h₂ h₃
    exact ⟨h₁,h₂,mem_interior_iff_mem_nhds.mp h₃⟩
  exact h.exists

variable [Fintype ι]

theorem rational_strict (H : ScalarIC ι) (hn : 0 < n) (hpow : ∀ i, H.power i = 1)
    (hp : H.average (ScalarIC.messages u) (fun j => (u j).X))
    (W : Set (Encoder u)) (hw : W ∈ 𝓝 (fun i => (u i).X)) :
    ∃ Y ∈ W, (∀ i m t, ∃ q : ℚ, Y i m t = (q : ℝ)) ∧
      ∀ i, (∫ m, ‖Y i m‖ ^ 2 ∂Fano.uniform (u i).M) < n := by
  let X : Encoder u := fun i => (u i).X
  obtain ⟨t,ht,ht',hw'⟩ := contract u X W hw
  have hh (i : ι) : cost u (t • X) i < n := by
    have hc : cost u X i ≤ n := by
      have hb := (hp i).2
      rw [ScalarIC.expected_energy_eq, hpow, Rat.cast_one, mul_one] at hb
      exact hb
    have eq : cost u (t • X) i = t^2 * cost u X i := by
      simp only [cost, Pi.smul_apply, norm_smul, mul_pow, integral_const_mul,
        Real.norm_eq_abs, sq_abs]
    rw [eq]
    refine (mul_le_mul_of_nonneg_left hc (sq_nonneg t)).trans_lt ?_
    exact mul_lt_of_lt_one_left (by positivity) (by nlinarith)
  have hw'' : ∀ᶠ Y in 𝓝 (t • X), ∀ i, cost u Y i < n :=
    eventually_all.mpr fun i => (cost_continuous u i).continuousAt.eventually (gt_mem_nhds (hh i))
  obtain ⟨Y,hY,hq⟩ := rational_near u (t • X) (inter_mem hw' hw'')
  exact ⟨Y,hY.1,hq,hY.2⟩

/-- All users and all message tuples share the same rational encoder choice. -/
theorem perturb_encoders (H : ScalarIC ι) (hn : 0 < n) (hpow : ∀ i, H.power i = 1)
    (hp : H.average (ScalarIC.messages u) (fun j => (u j).X))
    (U : ι → Set (Space n)) (hU : ∀ i, U i ∈ 𝓝 0) :
    ∃ Y : Encoder u, (∀ i m t, ∃ q : ℚ, Y i m t = (q : ℝ)) ∧
      (∀ i, (∫ m, ‖Y i m‖ ^ 2 ∂Fano.uniform (u i).M) < n) ∧
      ∀ (m : ScalarIC.Messages u) i, H.signal (fun j => Y j (m j)) i -
        H.signal (fun j => (u j).X (m j)) i ∈ U i := by
  classical
  let X : Encoder u := fun i => (u i).X
  let d (m : ScalarIC.Messages u) (i : ι) (Y : Encoder u) :=
    H.signal (fun j => Y j (m j)) i - H.signal (fun j => (u j).X (m j)) i
  have hw : ∀ᶠ Y in 𝓝 X, ∀ m i, d m i Y ∈ U i := by
    refine eventually_all.mpr fun m => eventually_all.mpr fun i => ?_
    have hd : Continuous (d m i) := by unfold d ScalarIC.signal; fun_prop
    have h : d m i X = 0 := sub_self _
    exact (hd.tendsto X).eventually (h.symm ▸ hU i)
  obtain ⟨Y,hY,hq,he⟩ := rational_strict u H hn hpow hp _ hw
  exact ⟨Y,hq,he,hY⟩

end Networks.ICSum
