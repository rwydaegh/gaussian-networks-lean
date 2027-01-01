import Networks.GapGateChoice

/-! Compose the direct relay construction with the uniform computability
obstruction. The theorem lists the two graph-witness branches, the analytic
comparison, and the effective network representation as hypotheses. -/

noncomputable section

namespace Networks.GapCore

open Capacity
open scoped Classical

/-- The uniform inputs from the projection construction and the heat score
comparison for the one-copy relay construction. -/
structure UniformCore {slots : ℕ} (count : ℕ → ℕ)
    (E : (e : ℕ) → EdgeSet (Fin (count e)) (Fin slots)) where
  links : Links
  η : ℝ
  κ : ℝ
  δ : ℝ
  K : ℝ
  degree : ℕ
  η_pos : 0 < η
  edgeBudget : 3 * η ≤ κ
  δ_pos : 0 < δ
  price_nonneg : 0 ≤ K
  rateBounds : ∀ b, 0 < pairedTarget (T := Fin slots) links b ∧
    pairedTarget (T := Fin slots) links b < Real.log 2 / 2
  cliques : ∀ e j, cliqueEdges j ⊆ E e
  boundedDegree : ∀ e v, ((E e).filter fun f => f.1 = v).card ≤ degree
  high : ∀ e, Halts e → Perfect (E e)
  low : ∀ e, ¬ Halts e → Sound (E e) δ
  comparison : ∀ e, FiniteComparison (channel (E e) links) (E e)
    (coreTarget (J := Fin (count e)) (T := Fin slots) links) η κ K

/-- The decoder's input supplies the effective data representation. This
interface identifies the interpreted capacity with that of the concrete
six-relay graph, rather than assuming an abstract gap directly. -/
structure DirectEncoding {slots : ℕ} (count : ℕ → ℕ)
    (E : (e : ℕ) → EdgeSet (Fin (count e)) (Fin slots))
    (l : Links) (h : Bool → ℚ) (α : Type) [Primcodable α]
    (nodeCount : α → ℕ) (capacityNats : α → ℝ) (allowed : α → Prop) where
  build : ℕ → α
  effective : Computable build
  legal : ∀ e, allowed (build e)
  nodes : ∀ e, nodeCount (build e) = 6 * (count e * slots * 2) + 2
  semantics : ∀ e, capacityNats (build e) =
    (Gap.channel (channel (E e) l) (fun i => h i.2)).averageCapacity

private theorem vertices_from_nodes {N m : ℕ} (h : N = 6 * (m * 2) + 2) : (N - 2) / 12 = m := by
  omega

private theorem nats_linear_loss {γ : ℝ} (hγ : 0 < γ) {v : ℕ} (hv : 0 < v) :
    γ * (6 * (v * 2) + 2) / 16 ≤ γ * (v * 2) := by
  have hw : (1 : ℝ) ≤ v := by exact_mod_cast hv
  nlinarith only [mul_nonneg hγ.le (sub_nonneg.mpr hw), hγ.le]

/-- The direct DAG construction gives a linear error obstruction in the
actual number of nodes. The same positive error coefficient works across
all encoded instances of the supplied family. -/
theorem no_direct_linear {slots : ℕ} (hslots : 1 < slots) {count : ℕ → ℕ}
    (hc : Computable count) (hcPos : ∀ e, 0 < count e)
    {E : (e : ℕ) → EdgeSet (Fin (count e)) (Fin slots)} (U : UniformCore count E)
    {α : Type} [Primcodable α] {nodeCount : α → ℕ} {capacityNats : α → ℝ}
    {allowed : α → Prop}
    (hencoding : ∀ h : Bool → ℚ, (∀ b, Exact.PosDyadic (h b) ∧ h b < 1) →
      Nonempty (DirectEncoding count E U.links h α nodeCount capacityNats allowed)) :
    ∃ a : ℚ, 0 < a ∧ ¬ ∃ estimate : α →. QCode, Partrec estimate ∧
      ∀ i, allowed i → ∃ q ∈ estimate i,
        |(q.val : ℝ) - capacityNats i / Real.log 2| ≤ (a : ℝ) * (nodeCount i : ℝ) := by
  let θ := U.η * U.δ / 8
  let γ := (U.η * U.δ / 4 - θ) / (U.K + (U.degree + 2 : ℕ) + 5)
  have hθ : 0 < θ := by dsimp [θ]; exact div_pos (mul_pos U.η_pos U.δ_pos) (by norm_num)
  have hγ : 0 < γ := by
    apply div_pos _ (by have := U.price_nonneg; positivity)
    dsimp [θ]
    linarith only [mul_pos U.η_pos U.δ_pos]
  obtain ⟨h,hh⟩ := exists_pair_gains (T := Fin slots) U.links hθ U.rateBounds
  obtain ⟨B⟩ := hencoding h fun b => ⟨(hh b).1,(hh b).2.1⟩
  let S (x : α) : ℝ := ((nodeCount x - 2) / 12 : ℕ) *
    (Gap.gateRate (h false : ℝ) + Gap.gateRate (h true : ℝ))
  have hS (e : ℕ) : S (B.build e) = benchmark (fun i : Users (Fin (count e)) (Fin slots) => h i.2) := by
    unfold S
    rw [vertices_from_nodes (B.nodes e), benchmark_pair]
    simp [Vertex]
  have hc' : Computable (fun e => count e * slots) :=
    Primrec.nat_mul.to_comp.comp hc (Computable.const slots)
  obtain ⟨name,hname,hfast⟩ := GapDecision.name_of_gate_pairs hc' (h false) (h true)
  have hfast' (e j : ℕ) : |((name (e,j)).val : ℝ) - S (B.build e) / Real.log 2| ≤ (1/2 : ℝ)^j := by
    simpa only [S, vertices_from_nodes (B.nodes e), mul_div_assoc, Gap.gateRate] using hfast e j
  have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  obtain ⟨a, ha, haγ⟩ := exists_rat_btwn (show (0 : ℝ) < γ / (48 * Real.log 2) by positivity)
  obtain ⟨aCode, haCode⟩ := QCode.surjective_val a
  let tol (e : ℕ) : QCode := QCode.mul aCode (nodeCount (B.build e), 0, 0)
  have hnodes : Computable (fun e => nodeCount (B.build e)) := by
    have hb : Computable (fun e => count e * slots * 2) :=
      Primrec.nat_mul.to_comp.comp hc' (Computable.const 2)
    have hb' : Computable (fun e => 6 * (count e * slots * 2) + 2) :=
      Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 6) hb) (Computable.const 2)
    have he : (fun e => nodeCount (B.build e)) = fun e => 6 * (count e * slots * 2) + 2 := funext B.nodes
    rwa [he]
  have ht : Computable tol := QCode.mul_comp.comp (Computable.const aCode)
    (hnodes.pair ((Computable.const 0).pair (Computable.const 0)))
  have htval (e : ℕ) : ((tol e).val : ℝ) = (a : ℝ) * (nodeCount (B.build e) : ℝ) := by
    simp only [tol, QCode.val_mul, haCode, Rat.cast_mul]
    simp [QCode.val]
  have htpos (e : ℕ) : 0 < (tol e).val := by
    have hr : (0 : ℝ) < (tol e).val := by rw [htval,B.nodes]; positivity
    exact_mod_cast hr
  have high (e : ℕ) (he : Halts e) : capacityNats (B.build e) = S (B.build e) := by
    rw [B.semantics, hS]
    exact (yes_capacity_eq (by simpa) (U.high e he) U.links _
      (fun i => ⟨(hh i.2).1.1,(hh i.2).2.1⟩) (fun i => (hh i.2).2.2.2)).2
  have hcoef : 3 * (a : ℝ) * Real.log 2 ≤ γ / 16 := by
    have hm := (lt_div_iff₀ (show 0 < 48 * Real.log 2 by positivity)).mp haγ
    linarith only [hm]
  have low (e : ℕ) (he : ¬ Halts e) : capacityNats (B.build e) ≤
      S (B.build e) - 3 * (tol e).val * Real.log 2 := by
    have hgap := (no_capacity_le (U.cliques e) U.links U.η_pos.le U.edgeBudget U.price_nonneg
      (U.low e he) (U.comparison e) U.degree (U.boundedDegree e)
      (fun i => h i.2) (fun i => Set.mem_Icc.mpr ⟨by exact_mod_cast (hh i.2).1.1.le,
        by exact_mod_cast (hh i.2).2.1.le⟩) (fun i => (hh i.2).2.2.1.le)).2
    rw [B.semantics, hS]
    refine hgap.trans (sub_le_sub_left ?_ _)
    have hp : (0 : ℝ) ≤ nodeCount (B.build e) := Nat.cast_nonneg _
    have hb := mul_le_mul_of_nonneg_right hcoef hp
    have hlin := nats_linear_loss hγ (Nat.mul_pos (hcPos e) (by omega : 0 < slots))
    rw [htval,B.nodes] at *
    simp only [Users,Vertex,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
      Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    push_cast at hb hlin
    dsimp [γ] at hb hlin
    push_cast at hb hlin
    simp only [div_eq_mul_inv] at hb hlin ⊢
    nlinarith only [hb,hlin]
  refine ⟨a, by exact_mod_cast ha, ?_⟩
  rintro ⟨estimate, hestimate, hacc⟩
  exact GapDecision.no_uniform_capacity_approximation B.effective ht htpos hname hfast' high low
    ⟨estimate,hestimate,fun e => by simpa only [htval] using hacc _ (B.legal e)⟩

end Networks.GapCore

#print axioms Networks.GapCore.no_direct_linear
