import Networks.PackingBase
import Networks.PackingLocal

/-! Partition the projection residual by the question at the source of each
directed edge. This charges a comparison only once, while retaining a bound
on every clique and every edge needed for the local repair. -/

noncomputable section
namespace Networks.Packing.Test

open Capacity.Edge Expansion.Projection
open scoped Classical

variable {Q R : Type} {A : Q → Type} {k n : ℕ}

private def source (b : R → (x : Q) × A x) (e : Expansion.Edge (Vertex Q R k)) : Q :=
  match e.1 with
  | .inl v => v.1.1
  | .inr p => (b p.2).1

variable [Fintype Q] [Fintype R] (S : Test Q A k)
    (b : R → (x : Q) × A x) (Y : Vertex Q R k → Assignment (Fin n))

/-- The cliques of x and the edges that start there. -/
def localD (x : Q) : ℝ :=
  (∑ o : Option (Slot k), sqNorm ((∑ t, (Y (.inl ((x,o),t))).val) - 1)) +
  ∑ e ∈ (S.edges b).filter (fun e => source b e = x), overlap (Y e.1) (Y e.2)

theorem localD_nonneg (x : Q) : 0 ≤ S.localD b Y x :=
  add_nonneg (Finset.sum_nonneg fun _ _ => sqNorm_nonneg _)
    (Finset.sum_nonneg fun _ _ => overlap_nonneg _ _)

theorem sum_localD : ∑ x, S.localD b Y x = residual id (S.edges b) Y := by
  unfold localD Expansion.Projection.residual Expansion.loss
  rw [Finset.sum_add_distrib, Finset.sum_fiberwise (S.edges b) (source b),
    Fintype.sum_prod_type]
  rfl

theorem localD_le_residual (x : Q) : S.localD b Y x ≤ residual id (S.edges b) Y := by
  rw [← S.sum_localD b Y]
  exact Finset.single_le_sum (fun y _ => S.localD_nonneg b Y y) (Finset.mem_univ x)

theorem edge_le_localD {v w : Old Q k} (h : S.OldRel v w) :
    sqNorm ((Y (.inl v)).val * (Y (.inl w)).val) ≤ S.localD b Y v.1.1 := by
  rw [← overlap_eq]
  unfold localD
  refine le_trans ?_ (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sqNorm_nonneg _))
  have he : (.inl v, .inl w) ∈ (S.edges b).filter (fun e => source b e = v.1.1) :=
    Finset.mem_filter.mpr ⟨S.old_mem_edges b h, rfl⟩
  exact Finset.single_le_sum (fun e _ => overlap_nonneg (Y e.1) (Y e.2)) he

theorem clique_le_localD (x : Q) (o : Option (Slot k)) :
    sqNorm ((∑ t, (Y (.inl ((x,o),t))).val) - 1) ≤ S.localD b Y x := by
  unfold localD
  refine le_trans ?_ (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => overlap_nonneg _ _))
  exact Finset.single_le_sum (f := fun u : Option (Slot k) =>
    sqNorm ((∑ t, (Y (.inl ((x,u),t))).val) - 1))
    (fun _ _ => sqNorm_nonneg _) (Finset.mem_univ o)

private theorem clique_pair_le (x : Q) (o : Option (Slot k)) (s r : Slot k) (hne : s ≠ r) :
    sqNorm ((Y (.inl ((x,o),s))).val * (Y (.inl ((x,o),r))).val) ≤ S.localD b Y x := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact S.edge_le_localD b Y (v := ((x,o),s)) (w := ((x,o),r))
      (Or.inl ⟨(x,o),s,r,h,rfl,rfl⟩)
  · rw [← GraphUpper.sqNorm_transpose, Matrix.transpose_mul,
      (Y _).property.1, (Y _).property.1]
    exact S.edge_le_localD b Y (v := ((x,o),r)) (w := ((x,o),s))
      (Or.inl ⟨(x,o),r,s,h,rfl,rfl⟩)

/-- The graph provides all local hypotheses, including reversed clique
products and the filler constraints. -/
theorem local_bounds (x : Q) : Local (S.color x) (fun t => Y (.inl (anchor x t)))
    (fun t s => Y (.inl (copy x t s))) (S.localD b Y x) := by
  refine ⟨S.localD_nonneg b Y x, S.injective x, S.clique_le_localD b Y x none,
    fun t => S.clique_le_localD b Y x (some t), S.clique_pair_le b Y x none,
    fun t => S.clique_pair_le b Y x (some t), ?_, ?_⟩
  · intro t s hs
    rw [← GraphUpper.sqNorm_transpose, Matrix.transpose_mul,
      (Y _).property.1, (Y _).property.1]
    exact S.edge_le_localD b Y (v := copy x t s) (w := anchor x t)
      (Or.inr (Or.inl ⟨x,t,s,hs,rfl,rfl⟩))
  · intro t a s hst hsa
    exact S.edge_le_localD b Y (v := S.answer x t a) (w := anchor x s)
      (Or.inr (Or.inr (Or.inl ⟨x,t,a,s,hst,hsa,rfl,rfl⟩)))

end Networks.Packing.Test
