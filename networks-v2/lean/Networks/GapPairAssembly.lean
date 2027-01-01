import Networks.GapAugConverse
import Networks.GapAugLower
import Networks.GapGraphLink
import Networks.PriceGapPower
import Networks.GapGateChoice

/-! Choose two gate gains and one positive rate loss for all graphs in the
uniform comparison family. Rates are in nats per channel use. -/

noncomputable section

namespace Networks.GapCore

variable {slots D : ℕ}

def gateBackoff (a : PriceGap.Data slots D) (δ : ℝ) : ℝ := a.η * δ / 8

def augmentationGap (a : PriceGap.Data slots D) (δ : ℝ) : ℝ :=
  (a.η * δ / 4 - gateBackoff a δ) / (a.K + (D + 2 : ℕ) + 5)

theorem gateBackoff_pos (a : PriceGap.Data slots D) {δ : ℝ} (hδ : 0 < δ) :
    0 < gateBackoff a δ := by
  unfold gateBackoff
  exact div_pos (mul_pos a.η_pos hδ) (by norm_num)

theorem augmentationGap_pos (a : PriceGap.Data slots D) {δ : ℝ} (hδ : 0 < δ) :
    0 < augmentationGap a δ := by
  unfold augmentationGap gateBackoff
  apply div_pos _ (by have := a.price_nonneg; positivity)
  linarith only [mul_pos a.η_pos hδ]

structure Gates (a : PriceGap.Data slots D) (δ : ℝ) where
  gain : Bool → ℚ
  dyadic : ∀ b, Exact.PosDyadic (gain b)
  lt_one : ∀ b, gain b < 1
  lower : ∀ b, pairedTarget (T := Fin slots) a.links b - gateBackoff a δ < Gap.gateRate (gain b : ℝ)
  upper : ∀ b, Gap.gateRate (gain b : ℝ) < pairedTarget (T := Fin slots) a.links b

theorem exists_gates (a : PriceGap.Data slots D) {δ : ℝ} (hδ : 0 < δ) :
    Nonempty (Gates a δ) := by
  obtain ⟨h,hh⟩ := exists_pair_gains (T := Fin slots) a.links (gateBackoff_pos a hδ) a.rateBounds
  exact ⟨⟨h,fun b => (hh b).1,fun b => (hh b).2.1,fun b => (hh b).2.2.1,fun b => (hh b).2.2.2⟩⟩

variable {J : Type} [Fintype J] [DecidableEq J]

def Gates.ofUser {a : PriceGap.Data slots D} {δ : ℝ} (g : Gates a δ) :
    Users J (Fin slots) → ℚ := fun i => g.gain i.2

theorem Gates.abs_le_one {a : PriceGap.Data slots D} {δ : ℝ} (g : Gates a δ) (b : Bool) :
    |g.gain b| ≤ 1 := by
  rw [abs_of_pos (g.dyadic b).1]
  exact (g.lt_one b).le

/-- The converse holds for every bank and padding configuration. -/
theorem no_augCapacity_le (a : PriceGap.Data slots D) {δ : ℝ} (g : Gates a δ)
    {E : EdgeSet J (Fin slots)} (hB : Heat.Bounded D E)
    (hE : ∀ j, cliqueEdges j ⊆ E) (hD : Sound E δ)
    (focus : Users J (Fin slots)) (m p : ℕ) :
    let H := Gap.augChannel (channel E a.links) g.ofUser focus m p
    H.capacity ≤ benchmark (g.ofUser (J := J)) - augmentationGap a δ * Fintype.card (Users J (Fin slots)) ∧
    H.averageCapacity ≤ benchmark (g.ofUser (J := J)) - augmentationGap a δ * Fintype.card (Users J (Fin slots)) := by
  have hcmp : FiniteComparison (channel E a.links) E (coreTarget (J := J) (T := Fin slots) a.links) a.η a.κ a.K :=
    fun {n} hn => a.comparison E hB (n := n) hn
  have he := entropyPrice hE a.η_pos.le a.edgeBudget a.price_nonneg hD hcmp
  have hcap := Gap.augCapacity_le_of_entropyPrice (m := m) (p := p) (channel E a.links) g.ofUser focus
    (fun _ => rfl) (fun i => Set.mem_Icc.mpr ⟨by exact_mod_cast (g.dyadic i.2).1.le,
      by exact_mod_cast (g.lt_one i.2).le⟩) he (neighbors E) (self_mem_neighbors E)
    (gain_eq_zero_of_notMem_neighbors E a.links) (D+2)
    (neighbors_multiplicity E D (fun v => (outgoing_card_filter E v).trans_le (hB.outdegree v)))
    (benchmark_ge a.links g.ofUser (fun i => (g.lower i.2).le))
  simpa only [benchmark, augmentationGap, div_mul_eq_mul_div] using hcap

/-- On a perfect projection graph, the selected bank configuration and
all padding configurations attain the benchmark under both powers. -/
theorem yes_augCapacity_eq (hT : 1 < slots) (a : PriceGap.Data slots D)
    {δ : ℝ} (g : Gates a δ) {E : EdgeSet J (Fin slots)} (hE : Perfect E)
    (focus : Users J (Fin slots)) (m p : ℕ)
    (hm : m = 0 ∨ m = 2^(Fintype.card (Users J (Fin slots))) + 4) :
    let H := Gap.augChannel (channel E a.links) g.ofUser focus m p
    H.capacity = benchmark (g.ofUser (J := J)) ∧ H.averageCapacity = benchmark (g.ofUser (J := J)) := by
  apply Gap.augCapacity_eq_gate_sum_of_achievable
  exact Gap.augLower (channel E a.links) g.ofUser focus m p (target a.links) hm
    (fun i => ⟨(g.dyadic i.2).1,g.lt_one i.2⟩) (fun i => g.upper i.2)
    (achievable (by simpa) hE a.links) (fun _ => rfl)

end Networks.GapCore

#print axioms Networks.GapCore.no_augCapacity_le
#print axioms Networks.GapCore.yes_augCapacity_eq
