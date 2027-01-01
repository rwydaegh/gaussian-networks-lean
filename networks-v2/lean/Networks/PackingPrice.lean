import Networks.PackingRecovery
import Networks.PackingLift
import Networks.PackingQuestions
import Networks.DoveVectorBase
import Networks.PriceGraph

/-! The rank criterion. The graph and the recovery coefficient are chosen
before the supported point or its supporting direction. -/

noncomputable section
namespace Networks.Packing

open Expansion.Projection

variable {Q V : Type} [Fintype Q] [Fintype V] {d : ℕ}

private theorem divide_error {a x ε : ℝ} (h : |a - x / 3| < ε)
    {L : ℝ} (hL : 1 ≤ L) : |a / L - x / (3 * L)| < ε := by
  rw [← div_div, ← sub_div, abs_div]
  have hL' := lt_of_lt_of_le zero_lt_one hL
  rw [abs_of_pos hL']
  exact (div_le_self (abs_nonneg _) hL).trans_lt h

private theorem outcomes_nonempty (S : Graph.QuestionTest Q V)
    {n : ℕ} (hn : 0 < n) (F : V → Assignment (Fin n))
    (hs : ∀ q, ∑ i ∈ S.occurrences q, (F i).val = 1) (q : Q) :
    Nonempty (Outcome S q) := by
  by_contra h
  have he : S.occurrences q = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
    (fun i hi => h ⟨⟨i,hi⟩⟩)
  have hz := hs q
  rw [he,Finset.sum_empty] at hz
  let i : Fin n := ⟨0,hn⟩
  have hbad := congrArg (fun M => M i i) hz
  simp at hbad

private theorem weighted_recovery {R : Type} [Fintype R]
    {C K D L : ℝ} (hC : 0 ≤ C) (hL : L ≤ K * D)
    (s x w f : R → ℝ) (hs : ∀ j, 0 ≤ s j) (hw : ∀ j, w j ≤ f j + K * D)
    (hf : (∑ j, s j * (f j - x j / 3)) ≤ (∑ j, s j) * C * L) :
    (∑ j, s j * (w j - x j / 3)) ≤ (∑ j, s j) * ((C+1)*K) * D := by
  have hs' : 0 ≤ ∑ j, s j := Finset.sum_nonneg fun j _ => (hs j)
  have hsum : (∑ j, s j * (w j - x j / 3)) ≤
      ∑ j, (s j * (f j - x j / 3) + s j * (K * D)) := by
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith only [hw j]) (hs j)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hsum
  refine hsum.trans ((add_le_add_left (hf.trans
    (mul_le_mul_of_nonneg_left hL (mul_nonneg hs' hC))) _).trans_eq ?_)
  ring

/-- All coordinates of the chosen point are approached simultaneously,
even when the lower witnesses have nonzero forbidden products. -/
theorem price_approaches (S : Graph.QuestionTest Q V) (b : Fin d → V)
    (B : Set (Fin d → ℝ)) (hl : S.VectorApproaches b B) (x : Fin d → ℝ) (hx : x ∈ B) :
    Price.ApproxApproaches ((questions S).edges (select S ∘ b))
      (Price.ranks (Clique Q (Fintype.card V)) (Fintype.card V + 1) x) := by
  intro ε hε
  obtain ⟨n,hn,F,hs,_,hd,hr⟩ := hl x hx ε hε
  let X := fun q (a : Outcome S q) => F a.val
  have hX : PVM X := pvm_restrict S F hs
  have hdef : (questions S).loss X < ε := by
    rw [← defect_flatten S X hX]
    exact hd
  obtain ⟨m,hm,Y,hcore,hread,_,hloss⟩ := (questions S).lift (select S ∘ b) hn X hX
  refine ⟨m,hm,Y,?_,?_⟩
  · rintro (v | ⟨t,j⟩)
    · rw [hcore]
      simpa only [Price.ranks, Sum.elim_inl, sub_self, abs_zero] using hε
    · rw [hread]
      exact divide_error (hr j) (L := ((Fintype.card V + 1 : ℕ) : ℝ))
        (by exact_mod_cast Nat.succ_pos _)
  · intro e he
    have hu := Finset.single_le_sum (s := (questions S).edges (select S ∘ b))
      (f := fun z => overlap (Y z.1) (Y z.2)) (fun _ _ => overlap_nonneg _ _) he
    exact hu.trans_lt (hloss.trans_lt hdef)

/-- The estimate allows zero prices. The constant and the graph are fixed
before the supporting point and the direction, even when the input bound
is known only for some of the directions. -/
theorem price_control (S : Graph.QuestionTest Q V) (b : Fin d → V)
    (B : Set (Fin d → ℝ)) (hl : S.VectorApproaches b B) {C : ℝ} (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ x ∈ B, ∀ s : Fin d → ℝ, (∀ j, 0 ≤ s j) →
      (∀ n : ℕ, 0 < n → ∀ F : V → Assignment (Fin n),
        (∑ j, s j * (rank (F (b j)) - x j / 3)) ≤ (∑ j, s j) * C * S.defect F) →
      ∀ n : ℕ, 0 < n →
        ∀ Y : Vertex Q (Fin d) (Fintype.card V) → Assignment (Fin n),
        (∑ j, s j * ((∑ t, rank (Y (.inr (t,j)))) - x j / 3)) ≤
          (∑ j, s j) * K * residual id ((questions S).edges (select S ∘ b)) Y := by
  classical
  let T := questions S
  let r := select S ∘ b
  have hd : T.Degree T.H.card :=
    ⟨fun _ => Finset.card_le_card (Finset.filter_subset _ _),
      fun _ => Finset.card_le_card (Finset.filter_subset _ _)⟩
  obtain ⟨K,hK,hr⟩ := recovery (Fintype.card V) T.H.card
  refine ⟨(C+1)*K, by positivity, ?_⟩
  intro x hx s hs hu n hn Y
  obtain ⟨m,hm,X,hX,_⟩ := hl x hx 1 zero_lt_one
  let : ∀ q, Nonempty (Outcome S q) := outcomes_nonempty S hm X hX
  obtain ⟨F,hF,hL,hread⟩ := hr T r hd hn Y
  have hupper := hu n hn (flatten S F)
  rw [defect_flatten S F hF] at hupper
  exact weighted_recovery hC hL s x (fun j => ∑ t, rank (Y (.inr (t,j))))
    (fun j => rank (flatten S F (b j))) hs hread hupper

/-- Vector soundness and simultaneous approaching witnesses on a projection
test give one fixed disjoint-clique graph for the entire rank body. -/
theorem price_supported (S : Graph.QuestionTest Q V) (b : Fin d → V)
    (B : Set (Fin d → ℝ)) (hu : S.VectorSound b B) (hl : S.VectorApproaches b B) :
    Price.PackedBody B := by
  let T := questions S
  let r := select S ∘ b
  let k := Fintype.card V
  have hk : 0 < k := Fintype.card_pos_iff.mpr ⟨S.answer⟩
  obtain ⟨C,hC,hU⟩ := hu
  obtain ⟨K,hK,hctrl⟩ := price_control S b B hl hC
  refine ⟨Clique Q k, inferInstance, k+1, by omega, T.edges r,
    T.edges_loopless r, T.clique_subset r, K, hK.le, ?_⟩
  intro x hx
  refine ⟨price_approaches S b B hl x hx, ?_⟩
  intro s hs hsupp
  exact hctrl x hx s (fun j => (hs j).le) (hU x hx s hs hsupp)

/-- The rank and overlap part of the price criterion. The graph and the
admissible price scale are chosen before the point and the direction.
Zero prices are allowed on any subset of the selected coordinates. -/
def RankCriterion (B : Set (Fin d → ℝ)) : Prop :=
  ∃ J : Type, ∃ _ : Fintype J, ∃ L : ℕ, 2 ≤ L ∧
    ∃ E : Finset (Expansion.Edge (Price.Vertex J L (Fin d))),
      (∀ v, (v,v) ∉ E) ∧ (∀ j, cliqueEdges id (Fin L × Fin d) j ⊆ E) ∧
      ∃ K : ℝ, 0 < K ∧ ∀ x ∈ B,
        Price.ApproxApproaches E (Price.ranks J L x) ∧
        ∀ s : Fin d → ℝ, (∀ j, 0 ≤ s j) →
          (∀ y ∈ B, (∑ j, s j * y j) ≤ (∑ j, s j * x j)) →
          ∀ η κ : ℝ, 0 ≤ η → (∑ j, s j) * K ≤ η → 3 * η ≤ κ →
          ∀ n : ℕ, 0 < n → ∀ P : Price.Vertex J L (Fin d) → Assignment (Fin n),
          (∑ v, Sum.elim (fun _ => η) (fun w : Fin L × Fin d => s w.2) v *
            (rank (P v) - Price.ranks J L x v)) - κ * Expansion.loss E overlap P ≤ 0

/-- A support inequality for the question test transfers to the whole
graph. The upper estimate is used only at supporting directions. -/
theorem rank_criterion (S : Graph.QuestionTest Q V) (b : Fin d → V)
    (B : Set (Fin d → ℝ)) (hl : S.VectorApproaches b B) {C : ℝ} (hC : 0 ≤ C)
    (hu : ∀ x ∈ B, ∀ s : Fin d → ℝ, (∀ j, 0 ≤ s j) →
      (∀ y ∈ B, (∑ j, s j * y j) ≤ (∑ j, s j * x j)) →
      ∀ n : ℕ, 0 < n → ∀ F : V → Assignment (Fin n),
        (∑ j, s j * (rank (F (b j)) - x j / 3)) ≤ (∑ j, s j) * C * S.defect F) :
    RankCriterion B := by
  let T := questions S
  let r := select S ∘ b
  let k := Fintype.card V
  have hk : 0 < k := Fintype.card_pos_iff.mpr ⟨S.answer⟩
  obtain ⟨K,hK,hctrl⟩ := price_control S b B hl hC
  refine ⟨Clique Q k, inferInstance, k+1, by omega, T.edges r,
    T.edges_loopless r, T.clique_subset r, K, hK, ?_⟩
  intro x hx
  refine ⟨price_approaches S b B hl x hx, ?_⟩
  intro s hs hsupp η κ hη hpay hprice n hn P
  exact Price.pressure_three (Nat.succ_pos k) hn (T.edges r) (T.clique_subset r) P x s
    (hctrl x hx s hs (hu x hx s hs hsupp) n hn P) hη hpay hprice

end Networks.Packing
