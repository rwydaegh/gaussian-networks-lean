import Networks.GapCore
import Networks.ProjectedAWGN

noncomputable section

namespace Networks.GapCore

open Expansion.Projection CoreScore

structure Links where
  noise : ℚ
  weak : ℚ
  edge : ℚ
  a : ℚ
  b : ℚ

variable {J T : Type}

/-- The selected orientation is from an interfering sender to its receiver. -/
def gain [DecidableEq J] [DecidableEq T] (E : EdgeSet J T) (l : Links) :
    Users J T → Users J T → ℚ
  | (x,false),(y,false) => if x = y then l.a else if (y,x) ∈ E then l.weak * l.edge * l.a else 0
  | (x,false),(y,true) => if x = y then l.weak * l.b else 0
  | (x,true),(y,false) => if x = y then l.noise * l.a else 0
  | (x,true),(y,true) => if x = y then l.noise * l.b else 0

def channel [DecidableEq J] [DecidableEq T] (E : EdgeSet J T) (l : Links) :
    ScalarIC (Users J T) := ScalarIC.unit (gain E l)

variable [Fintype T]

def slotRank (T : Type) [Fintype T] : Bool → ℝ
  | false => 1 / Fintype.card T
  | true => 1 - 1 / Fintype.card T

def directGain (l : Links) : Bool → ℚ
  | false => l.a
  | true => l.noise * l.b

def target (l : Links) (i : Users J T) : ℝ :=
  CoreScore.isolatedRate (directGain l i.2) (slotRank T i.2)

private theorem slotRank_pos (h : 1 < Fintype.card T) (b : Bool) : 0 < slotRank T b := by
  have hu : (1 : ℝ) < Fintype.card T := by exact_mod_cast h
  cases b
  · exact div_pos zero_lt_one (zero_lt_one.trans hu)
  · exact sub_pos.mpr ((div_lt_one (zero_lt_one.trans hu)).mpr hu)

variable {n : ℕ}

private def direction (P : Vertex J T → Assignment (Fin n)) (i : Users J T) : Assignment (Fin n) :=
  if i.2 then ⟨1 - (P i.1).val, Capacity.Edge.complement_projection _ (P i.1).property⟩
  else P i.1

private theorem direction_rank (hn : 0 < n) (P : Vertex J T → Assignment (Fin n))
    (hr : ∀ v, rank (P v) = 1 / Fintype.card T) (i : Users J T) :
    rank (direction P i) = slotRank T i.2 := by
  rcases i with ⟨v, _ | _⟩
  · exact hr v
  · change Capacity.Edge.tau (1 - (P v).val) = 1 - 1 / Fintype.card T
    rw [show Capacity.Edge.tau (1 - (P v).val) = 1 - rank (P v) by
      simp only [rank,Capacity.Edge.tau,Matrix.trace_sub,Matrix.trace_one,Fintype.card_fin,
        sub_div,div_self (by positivity : (n : ℝ) ≠ 0)], hr]

private theorem product_zero {P Q : Assignment (Fin n)} (hd : 0 < n)
    (hz : overlap P Q = 0) : Q.val * P.val = 0 := by
  have hr : overlap Q P = 0 := by
    unfold overlap Capacity.Edge.tau at *
    rw [Matrix.trace_mul_comm]
    exact hz
  let M := Q.val * P.val
  have he : (∑ i, ∑ j, (M j i)^2) / (n : ℝ) = 0 := by
    rw [overlap_eq] at hr
    simpa only [M, Capacity.Edge.sqNorm, Capacity.Edge.tau, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.transpose_apply, ← pow_two, Fintype.card_fin] using hr
  have hs := (div_eq_zero_iff.mp he).resolve_right (by positivity)
  have hc := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg (M j i)))).mp hs
  ext j i
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => sq_nonneg (M j i))).mp (hc i (Finset.mem_univ _)) j (Finset.mem_univ _))


omit [Fintype T] in
private theorem aligned [DecidableEq J] [DecidableEq T] (hd : 0 < n)
    {E : EdgeSet J T} {X : Vertex J T → Assignment (Fin n)}
    (hz : ∀ e ∈ E, overlap (X e.1) (X e.2) = 0)
    (l : Links) (i j : Users J T) (hne : i ≠ j)
    (hg : gain E l i j ≠ 0) :
    (direction X i).val * (direction X j).val = 0 := by
  rcases i with ⟨i, _ | _⟩ <;> rcases j with ⟨j, _ | _⟩
  · have h : i ≠ j := by rintro rfl; exact hne rfl
    have hij : (j,i) ∈ E := by
      by_contra ht
      exact hg (by simp [gain,h,ht])
    simp only [direction, Bool.false_eq_true, ↓reduceIte]
    exact product_zero (P := X j) (Q := X i) hd (hz (j,i) hij)
  · by_cases h : i = j
    · subst j
      simp [direction, mul_sub, (X i).property.2]
    · exact (hg (by simp [gain,h])).elim
  · by_cases h : i = j
    · subst j
      simp [direction, sub_mul, (X i).property.2]
    · exact (hg (by simp [gain,h])).elim
  · have h : i ≠ j := by rintro rfl; exact hne rfl
    exact (hg (by simp [gain,h])).elim

/-- A perfect assignment achieves the whole target vector at common word lengths. -/
theorem achievable [Fintype J] [DecidableEq T] [DecidableEq J] (hT : 1 < Fintype.card T)
    {E : EdgeSet J T} (h : Perfect E) (l : Links) :
    target l ∈ (channel E l).region := by
  obtain ⟨n, hn, P, hr, hz⟩ := h
  apply CoreScore.projected_region (channel E l) (direction P)
    CoreScore.singleProjectionCoding hn (fun _ => rfl) (aligned hn hz l) (target l)
  · intro i
    unfold target isolatedRate
    have hp := slotRank_pos hT i.2
    exact div_nonneg (mul_nonneg hp.le
      (Real.log_nonneg (by linarith [div_nonneg (sq_nonneg ((directGain l i.2 : ℚ) : ℝ)) hp.le]))) (by norm_num)
  · intro i
    rw [direction_rank hn P hr]
    rcases i with ⟨v, _ | _⟩ <;> simp [target, channel, ScalarIC.unit, gain, directGain]

section Neighborhoods

variable [Fintype J] [DecidableEq J] [DecidableEq T]

/-- The signal at a receiver uses the local pair and, at the first receiver,
first senders at incoming neighbors. -/
def neighbors (E : EdgeSet J T) (i : Users J T) : Finset (Users J T) :=
  Finset.univ.filter fun j => j.1 = i.1 ∨ (i.2 = false ∧ j.2 = false ∧ (j.1,i.1) ∈ E)

theorem self_mem_neighbors (E : EdgeSet J T) (i : Users J T) : i ∈ neighbors E i := by
  simp [neighbors]

theorem gain_eq_zero_of_notMem_neighbors (E : EdgeSet J T) (l : Links) (i j : Users J T)
    (h : j ∉ neighbors E i) : gain E l i j = 0 := by
  have hxy : i.1 ≠ j.1 := by
    intro he
    exact h (by simp [neighbors, he])
  rcases i with ⟨x, _ | _⟩ <;> rcases j with ⟨y, _ | _⟩
  all_goals simp only [gain, hxy, ↓reduceIte]
  split_ifs with he
  · exact (h (by simp [neighbors, he])).elim
  · rfl

/-- A sender appears as part of its local pair, and at most once per outgoing
edge. The bound is uniform over the total vertex count. -/
theorem neighbors_multiplicity (E : EdgeSet J T) (D : ℕ)
    (hD : ∀ v, (E.filter fun e => e.1 = v).card ≤ D) (x : Users J T) :
    (Finset.univ.filter fun i => x ∈ neighbors E i).card ≤ D + 2 := by
  let A := (Finset.univ : Finset Bool).image fun b => (x.1,b)
  let B := (E.filter fun e => e.1 = x.1).image fun e => (e.2,false)
  have hs : (Finset.univ.filter fun i => x ∈ neighbors E i) ⊆ A ∪ B := by
    intro i hi
    have he := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).2).2
    apply Finset.mem_union.mpr
    rcases he with hsame | ⟨hb, _, hedge⟩
    · exact Or.inl (Finset.mem_image.mpr ⟨i.2, Finset.mem_univ _, Prod.ext hsame rfl⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨(x.1,i.1),
        Finset.mem_filter.mpr ⟨hedge,rfl⟩, Prod.ext rfl hb.symm⟩)
  have ha : A.card ≤ 2 := by simp [A]
  have hb : B.card ≤ D := Finset.card_image_le.trans (hD x.1)
  exact (Finset.card_le_card hs).trans ((Finset.card_union_le A B).trans (by omega))

end Neighborhoods
end Networks.GapCore
