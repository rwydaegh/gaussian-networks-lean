import Networks.DoveSigns
import Networks.DoveSigned

/-! Joint spectral projections of finitely many commuting involutions. -/

namespace Networks.Dove

open scoped BigOperators

private theorem sum_bits_cons {A : Type*} [AddCommMonoid A] {k : ℕ}
    (F : Bits (k + 1) → A) :
    (∑ s, F s) = (∑ s : Bits k, F (Fin.cons true s)) + ∑ s : Bits k, F (Fin.cons false s) := by
  calc
    _ = ∑ p : Bool × Bits k, F (Fin.cons p.1 p.2) :=
      (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k + 1) => Bool)) _ _
        (fun _ => rfl)).symm
    _ = _ := by rw [Fintype.sum_prod_type, Fintype.sum_bool]

/-- Every finite family of commuting self-adjoint involutions is realized
by a joint signed context in the same rational star algebra. -/
theorem exists_signed_context {R : Type} [Ring R] [StarRing R] [Algebra ℚ R]
    [StarModule ℚ R] {k : ℕ} (X : Fin k → R) (hs : ∀ i, star (X i) = X i)
    (hsq : ∀ i, X i * X i = 1) (hc : ∀ i j, Commute (X i) (X j)) :
    ∃ Q : SignedContext R k, ∀ i, Q.sign i = X i := by
  classical
  induction k with
  | zero =>
    let _ : Unique (Bits 0) := ⟨⟨fun _ => false⟩, fun _ => funext fun i => Fin.elim0 i⟩
    exact ⟨{
      outcome := fun _ => 1
      sum_outcome := by rw [Fintype.sum_unique]
      outcome_star := fun _ => star_one R
      outcome_mul := fun s t => by simp [Subsingleton.elim s t]
    }, fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨Q, hQ⟩ := ih (fun i => X i.succ) (fun i => hs i.succ)
      (fun i => hsq i.succ) (fun i j => hc i.succ j.succ)
    let P := signProjection (X 0)
    have hP : Projection P := signProjection_proj (hs 0) (hsq 0)
    let B (b : Bool) : R := if b then 1 - P else P
    have hpartition : B true + B false = 1 := by
      change 1 - P + P = 1
      exact sub_add_cancel 1 P
    have hBproj (b : Bool) : Projection (B b) := by
      cases b
      · exact hP
      · change Projection (1 - P)
        constructor
        · rw [star_sub, star_one, hP.selfAdjoint]
        · calc
            (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
            _ = 1 - P := by rw [hP.idempotent, sub_add_cancel]
    have hBmul (b c : Bool) : B b * B c = if b = c then B b else 0 := by
      cases b <;> cases c
      · exact (hBproj false).idempotent
      · change P * (1 - P) = 0
        rw [mul_sub, mul_one, hP.idempotent, sub_self]
      · change (1 - P) * P = 0
        rw [sub_mul, one_mul, hP.idempotent, sub_self]
      · exact (hBproj true).idempotent
    have hBcomm (y : R) (hy : Commute y (X 0)) (b : Bool) : Commute y (B b) := by
      have hyP : Commute y P := by
        change y * ((1 / 2 : ℚ) • (1 + X 0)) = ((1 / 2 : ℚ) • (1 + X 0)) * y
        rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_add, add_mul, mul_one,
          one_mul, hy.eq]
      cases b
      · exact hyP
      · exact (Commute.one_right y).sub_right hyP
    have hQB (s : Bits k) (b : Bool) : Commute (Q.outcome s) (B b) := by
      apply hBcomm
      apply Q.commute_outcome
      intro i
      rw [hQ i]
      exact hc i.succ 0
    have hXP : X 0 * P = P := by
      change X 0 * ((1 / 2 : ℚ) • (1 + X 0)) = (1 / 2 : ℚ) • (1 + X 0)
      rw [Algebra.mul_smul_comm, mul_add, mul_one, hsq 0, add_comm]
    have hXB (b : Bool) : X 0 * B b = signed b (B b) := by
      cases b
      · exact hXP
      · change X 0 * (1 - P) = -(1 - P)
        rw [mul_sub, mul_one, hXP]
        have hx : X 0 = 2 * P - 1 := (signProjection_sign (X 0)).symm
        rw [hx]
        noncomm_ring
    let outcome (s : Bits (k + 1)) : R := B (s 0) * Q.outcome (Fin.tail s)
    let A : SignedContext R (k + 1) := {
      outcome := outcome
      sum_outcome := by
        rw [sum_bits_cons]
        simp only [outcome, Fin.cons_zero, Fin.tail_cons, ← Finset.mul_sum, Q.sum_outcome,
          mul_one, hpartition]
      outcome_star := by
        intro s
        change star (B (s 0) * Q.outcome (Fin.tail s)) = B (s 0) * Q.outcome (Fin.tail s)
        rw [star_mul, Q.outcome_star, (hBproj (s 0)).selfAdjoint, (hQB (Fin.tail s) (s 0)).eq]
      outcome_mul := by
        intro s t
        have hprod : outcome s * outcome t =
            (B (s 0) * B (t 0)) * (Q.outcome (Fin.tail s) * Q.outcome (Fin.tail t)) := by
          unfold outcome
          calc
            _ = B (s 0) * (Q.outcome (Fin.tail s) * B (t 0)) * Q.outcome (Fin.tail t) := by
              simp only [mul_assoc]
            _ = _ := by rw [(hQB (Fin.tail s) (t 0)).eq]; simp only [mul_assoc]
        rw [hprod, hBmul, Q.outcome_mul]
        by_cases h : s = t
        · subst t
          simp only [ite_true, outcome]
        · by_cases h₀ : s 0 = t 0
          · have ht : Fin.tail s ≠ Fin.tail t := by
              intro ht
              apply h
              calc
                s = Fin.cons (s 0) (Fin.tail s) := (Fin.cons_self_tail s).symm
                _ = Fin.cons (t 0) (Fin.tail t) := by rw [h₀, ht]
                _ = t := Fin.cons_self_tail t
            simp only [h, h₀, ht, ite_true, ite_false, mul_zero]
          · simp only [h, h₀, ite_false, zero_mul] }
    have eigen (i : Fin (k + 1)) (s : Bits (k + 1)) :
        X i * A.outcome s = signed (s i) (A.outcome s) := by
      change X i * (B (s 0) * Q.outcome (Fin.tail s)) =
        signed (s i) (B (s 0) * Q.outcome (Fin.tail s))
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [← mul_assoc, hXB]
        cases s 0 <;> simp [signed]
      · have hb := hBcomm (X j.succ) (hc j.succ 0) (s 0)
        rw [← mul_assoc, hb.eq, mul_assoc]
        have htail : X j.succ * Q.outcome (Fin.tail s) =
            signed (s j.succ) (Q.outcome (Fin.tail s)) := by
          rw [← hQ j]
          exact Q.sign_mul_outcome j (Fin.tail s)
        rw [htail]
        cases s j.succ <;> simp [signed]
    refine ⟨A, fun i => ?_⟩
    calc
      A.sign i = ∑ s, X i * A.outcome s := by simp only [SignedContext.sign, eigen]
      _ = X i := by rw [← Finset.mul_sum, A.sum_outcome, mul_one]

end Networks.Dove
