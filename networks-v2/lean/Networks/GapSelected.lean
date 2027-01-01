import Networks.GapPairAssembly
import Networks.GapAugEncode
import Networks.GapGraphLinkAccess
import Networks.GapScaled

/-! Instantiate the computable arbitrary-ceiling family on the actual
banked or unbanked and padded relay networks. -/

noncomputable section

namespace Networks.GapSelected

open GapCore GapScale GapScaled Capacity

/-- The effective packed graph family used by the hardness reduction. -/
structure HardFamily (L D : ℕ) where
  count : ℕ → ℕ
  count_comp : Computable count
  count_pos : ∀ e, 0 < count e
  edges : ∀ e, EdgeSet (Fin (count e)) (Fin L)
  access : GapAugEncode.GraphAccess count edges
  cliques : ∀ e j, cliqueEdges j ⊆ edges e
  degree : ∀ e, Heat.Bounded D (edges e)
  defect : ℝ
  defect_pos : 0 < defect
  high : ∀ e, Halts e → Perfect (edges e)
  low : ∀ e, ¬ Halts e → Sound (edges e) defect

variable {L D : ℕ}

/-- Computable ceiling and requested minimum size. -/
structure Ceiling where
  G : ℕ → ℕ
  effective : Computable G
  positive : ∀ N, 1 ≤ G N
  lower : ℕ

variable (F : HardFamily L D) (A : Ceiling)

def k₀ (e : ℕ) : ℕ := baseUsers L (F.count e)

theorem k₀_comp : Computable (k₀ F) := (baseUsers_comp L).comp F.count_comp

theorem k₀_pos (hL : 0 < L) (e : ℕ) : 0 < k₀ F e := by
  have := F.count_pos e
  unfold k₀ baseUsers
  positivity

def N (e : ℕ) : ℕ := finalSize A.lower (k₀ F e)
def r (e : ℕ) : ℕ := copyCount A.G A.lower (k₀ F e)
def k (e : ℕ) : ℕ := userCount A.G A.lower (k₀ F e)
def m (e : ℕ) : ℕ := bankCount A.G A.lower (k₀ F e)
def p (e : ℕ) : ℕ := padCount A.G A.lower (k₀ F e)

theorem N_comp : Computable (N F A) := (finalSize_comp A.lower).comp (k₀_comp F)

theorem r_pos (hL : 0 < L) (e : ℕ) : 0 < r F A e :=
  (selected_positivity A.G A.positive A.lower (k₀_pos F hL e)).1

abbrev CliqueIndex (e : ℕ) := Fin (r F A e) × Fin (F.count e)
abbrev UserIndex (e : ℕ) := Users (CliqueIndex F A e) (Fin L)

theorem user_card (e : ℕ) : Fintype.card (UserIndex F A e) = k F A e := by
  change _ = userCount A.G A.lower (baseUsers L (F.count e))
  rw [userCount_copies A.G A.lower L (F.count e)]
  simp only [UserIndex,CliqueIndex,Users,Vertex,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  rfl

def graph (e : ℕ) : EdgeSet (CliqueIndex F A e) (Fin L) :=
  copyEdges (F.edges e)

def focus (hL : 0 < L) (e : ℕ) : UserIndex F A e :=
  GapAugEncode.focus (r_pos F A hL e) (F.count_pos e) hL

variable (a : PriceGap.Data L D) (g : Gates a F.defect)

def network (hL : 0 < L) (e : ℕ) := Gap.augChannel (channel (graph F A e) a.links)
  g.ofUser (focus F A hL e) (m F A e) (p F A e)

def build : ℕ → GapAugEncode.Network :=
  GapAugEncode.encode (r := r F A) (m := m F A) (p := p F A) F.access a.links g.gain

theorem build_comp : Computable (build F A a g) :=
  GapAugEncode.encode_computable F.access a.links g.gain F.count_comp
    ((copyCount_comp A.effective A.lower).comp (k₀_comp F))
    ((bankCount_comp A.effective A.lower).comp (k₀_comp F))
    ((padCount_comp A.effective A.lower).comp (k₀_comp F))

theorem build_nodes (hL : 0 < L) (e : ℕ) :
    GapAugEncode.nodeCount (build F A a g e) = N F A e := by
  unfold build
  rw [GapAugEncode.encode_nodes]
  have hcard := user_card F A e
  simp only [UserIndex,CliqueIndex,Users,Vertex,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at hcard
  rw [hcard]
  have hc := selected_count A.G A.positive A.lower (k₀_pos F hL e)
  change 2 * m F A e + 6 * k F A e + 2 + p F A e = N F A e at hc
  omega

theorem build_capacity (hL : 0 < L) (e : ℕ) :
    (GapAugEncode.decode (build F A a g e)).averageCapacity = (network F A a g hL e).averageCapacity :=
  GapAugEncode.decode_capacity F.access a.links g.gain e (r_pos F A hL e) (F.count_pos e) hL

def S (e : ℕ) : ℝ := benchmark (g.ofUser (J := CliqueIndex F A e))

theorem yes_both (hL : 1 < L) (e : ℕ) (he : Halts e) :
    let H := network F A a g (by omega) e
    H.capacity = S F A a g e ∧ H.averageCapacity = S F A a g e := by
  have hm := selected_bank A.G A.lower (k₀ F e)
  change m F A e = 0 ∨ m F A e = bankSize (k F A e) at hm
  rw [← user_card F A e] at hm
  exact yes_augCapacity_eq hL a g (perfect_copies (F.high e he)) (focus F A (by omega) e)
    (m F A e) (p F A e) hm

def threshold (e : ℕ) : ℝ :=
  S F A a g e - augmentationGap a F.defect * (scale (N F A e) (A.G (N F A e)) : ℝ) / 32

theorem no_both (hL : 0 < L) (e : ℕ) (he : ¬ Halts e) :
    let H := network F A a g hL e
    H.capacity ≤ threshold F A a g e ∧ H.averageCapacity ≤ threshold F A a g e := by
  have hcap := no_augCapacity_le a g (bounded_copies (F.degree e))
    (clique_subset_copies (F.cliques e)) (sound_copies (F.low e he))
    (focus F A hL e) (m F A e) (p F A e)
  rw [user_card F A e] at hcap
  have hl := sub_le_sub_left (selected_gap A.G A.positive A.lower (k₀_pos F hL e)
    (augmentationGap_pos a F.defect_pos).le) (S F A a g e)
  exact ⟨hcap.1.trans hl,hcap.2.trans hl⟩

theorem yes (hL : 1 < L) (e : ℕ) (he : Halts e) :
    (network F A a g (by omega) e).averageCapacity = S F A a g e := (yes_both F A a g hL e he).2

theorem no (hL : 0 < L) (e : ℕ) (he : ¬ Halts e) :
    (network F A a g hL e).averageCapacity ≤
      S F A a g e - augmentationGap a F.defect * (scale (N F A e) (A.G (N F A e)) : ℝ) / 32 :=
  (no_both F A a g hL e he).2

/-- There are two gate types, each occurring this many times. -/
def pairCount (e : ℕ) : ℕ := r F A e * F.count e * L

theorem pairCount_comp : Computable (pairCount F A) := by
  have hr : Computable (r F A) := (copyCount_comp A.effective A.lower).comp (k₀_comp F)
  exact Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.to_comp.comp hr F.count_comp) (.const L)

/-- The gate benchmark has one uniform computable name in bits per use. -/
theorem name : ∃ q : ℕ × ℕ → QCode, Computable q ∧ ∀ e j,
    |((q (e,j)).val : ℝ) - S F A a g e / Real.log 2| ≤ (1/2 : ℝ)^j := by
  obtain ⟨q,hq,hfast⟩ := GapDecision.name_of_gate_pairs (pairCount_comp F A) (g.gain false) (g.gain true)
  refine ⟨q,hq,fun e j => ?_⟩
  unfold S Gates.ofUser
  rw [benchmark_pair]
  simpa only [Vertex,CliqueIndex,Fintype.card_prod,Fintype.card_fin,mul_div_assoc,Gap.gateRate,pairCount]
    using hfast e j

end Networks.GapSelected
