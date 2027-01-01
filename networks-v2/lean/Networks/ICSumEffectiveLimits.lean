import Networks.ICSumTableBoxesCertificate

/-! The clipping radius and the precision used for the Gaussian interval
probabilities are two separate indices. Both may be searched over. -/

noncomputable section
namespace Networks.ICSum

open Filter
open scoped Topology

/-- Each finite evaluation is a lower bound. First refine the probabilities
of the finitely many cells, then let the clipping radius grow. -/
def Below (f : ℕ → ℕ → ℝ) (x : ℝ) : Prop :=
  (∀ t k, f t k ≤ x) ∧ ∃ g : ℕ → ℝ, (∀ t, Tendsto (f t) atTop (𝓝 (g t))) ∧
    Tendsto g atTop (𝓝 x)

namespace Below

variable {ι : Type} [Fintype ι]

theorem zero : Below (fun _ _ => 0) 0 :=
  ⟨fun _ _ => le_rfl, fun _ => 0, fun _ => tendsto_const_nhds, tendsto_const_nhds⟩

theorem sum {f : ι → ℕ → ℕ → ℝ} {x : ι → ℝ} (h : ∀ i, Below (f i) (x i)) :
    Below (fun t k => ∑ i, f i t k) (∑ i, x i) := by
  choose g hg using fun i => (h i).2
  exact ⟨fun t k => Finset.sum_le_sum fun i _ => (h i).1 t k, fun t => ∑ i, g i t,
    fun t => tendsto_finsetSum _ fun i _ => (hg i).1 t,
    tendsto_finsetSum _ fun i _ => (hg i).2⟩

theorem div {f : ℕ → ℕ → ℝ} {x d : ℝ} (h : Below f x) (hd : 0 ≤ d) :
    Below (fun t k => f t k / d) (x / d) := by
  obtain ⟨hb,g,hg,ht⟩ := h
  exact ⟨fun t k => div_le_div_of_nonneg_right (hb t k) hd, fun t => g t / d,
    fun t => (hg t).div_const _, ht.div_const _⟩

theorem failure {f : ι → ℕ → ℕ → ℝ} {x : ι → ℝ} (h : ∀ i, Below (f i) (x i)) :
    (∀ t k, (∑ i, (1 - x i)) ≤ ∑ i, (1 - f i t k)) ∧
      ∃ g : ℕ → ℝ, (∀ t, Tendsto (fun k => ∑ i, (1 - f i t k)) atTop (𝓝 (g t))) ∧
        Tendsto g atTop (𝓝 (∑ i, (1 - x i))) := by
  choose g hg using fun i => (h i).2
  exact ⟨fun t k => Finset.sum_le_sum fun i _ => sub_le_sub_left ((h i).1 t k) 1,
    fun t => ∑ i, (1 - g i t),
    fun t => tendsto_finsetSum _ fun i _ => tendsto_const_nhds.sub ((hg i).1 t),
    tendsto_finsetSum _ fun i _ => tendsto_const_nhds.sub (hg i).2⟩

end Below
end Networks.ICSum
