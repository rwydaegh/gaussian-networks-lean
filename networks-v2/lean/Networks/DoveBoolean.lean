import Networks.DoveFamily

/-! Exact Boolean questions from commuting pairs of real matrix projections. -/

namespace Networks.Dove

noncomputable section

private def pick {A : Type*} [One A] [Sub A] (P : A) (b : Bool) : A :=
  if b then P else 1 - P

private theorem sum_bool_pair {A : Type*} [AddCommMonoid A] (f : Bool → A) :
    ∑ b, f b = f false + f true := by
  rw [show (Finset.univ : Finset Bool) = {false, true} by decide]
  simp

private theorem pick_sum {A : Type*} [Ring A] (P : A) : ∑ b, pick P b = 1 := by
  rw [sum_bool_pair]
  simp [pick]

private theorem pick_mul {A : Type*} [Ring A] [StarRing A] {P : A} (hP : Projection P)
    (a b : Bool) : pick P a * pick P b = if a = b then pick P a else 0 := by
  cases a <;> cases b <;> simp [pick, sub_mul, mul_sub, hP.idempotent]

private theorem pick_star {A : Type*} [Ring A] [StarRing A] {P : A} (hP : Projection P)
    (a : Bool) : star (pick P a) = pick P a := by
  cases a <;> simp [pick, hP.selfAdjoint]

private theorem commute_pick_right {A : Type*} [Ring A] {P Q : A}
    (h : Commute P Q) (b : Bool) : Commute P (pick Q b) := by
  cases b
  · exact (Commute.one_right P).sub_right h
  · exact h

private theorem commute_pick {A : Type*} [Ring A] {P Q : A}
    (h : Commute P Q) (a b : Bool) : Commute (pick P a) (pick Q b) :=
  (commute_pick_right (commute_pick_right h b).symm a).symm

private theorem mul_pick {A : Type*} [Ring A] [StarRing A] {P : A} (hP : Projection P)
    (a : Bool) : P * pick P a = if a then pick P a else 0 := by
  cases a <;> simp [pick, mul_sub, hP.idempotent]

variable {d : ℕ} {P Q : Mat d}

private def pairOutcome (P Q : Mat d) (o : Bool × Bool) : Mat d :=
  pick P o.1 * pick Q o.2

private theorem pairOutcome_mul (hc : Commute P Q) (a b : Bool × Bool) :
    pairOutcome P Q a * pairOutcome P Q b =
      (pick P a.1 * pick P b.1) * (pick Q a.2 * pick Q b.2) := by
  calc
    _ = pick P a.1 * (pick Q a.2 * pick P b.1) * pick Q b.2 := by
      simp only [pairOutcome, mul_assoc]
    _ = _ := by
      rw [← (commute_pick hc b.1 a.2).eq]
      simp only [mul_assoc]

private def pairJoint (hP : Projection P) (hQ : Projection Q)
    (hc : Commute P Q) : Joint (Bool × Bool) d where
  Y := pairOutcome P Q
  proj o := by
    constructor
    · simp only [pairOutcome, star_mul, pick_star hP, pick_star hQ]
      exact (commute_pick hc o.1 o.2).eq.symm
    · rw [pairOutcome_mul hc, pick_mul hP, pick_mul hQ]
      simp [pairOutcome]
  sum := by
    rw [Fintype.sum_prod_type]
    simp only [pairOutcome, ← Finset.mul_sum, pick_sum, mul_one]
  orth a b hne := by
    rw [pairOutcome_mul hc, pick_mul hP, pick_mul hQ]
    by_cases hfst : a.1 = b.1
    · have hsnd : a.2 ≠ b.2 := fun hsnd => hne (Prod.ext hfst hsnd)
      simp [hsnd]
    · simp [hfst]

private theorem pairJoint_left (hP : Projection P) (hQ : Projection Q)
    (hc : Commute P Q) : Reads (pairJoint hP hQ hc) P Prod.fst := by
  intro o
  change P * (pick P o.1 * pick Q o.2) =
    if o.1 then pick P o.1 * pick Q o.2 else 0
  rw [← mul_assoc, mul_pick hP]
  cases o.1 <;> simp

private theorem pairJoint_right (hP : Projection P) (hQ : Projection Q)
    (hc : Commute P Q) : Reads (pairJoint hP hQ hc) Q Prod.snd := by
  intro o
  change Q * (pick P o.1 * pick Q o.2) =
    if o.2 then pick P o.1 * pick Q o.2 else 0
  rw [← mul_assoc, (commute_pick_right hc.symm o.1).eq, mul_assoc, mul_pick hQ]
  cases o.2 <;> simp

/-- Two commuting projections admit a joint Boolean measurement. -/
theorem joint_pair (hP : Projection P) (hQ : Projection Q) (hc : Commute P Q) :
    ∃ J : Joint (Bool × Bool) d, Reads J P Prod.fst ∧ Reads J Q Prod.snd :=
  ⟨pairJoint hP hQ hc, pairJoint_left hP hQ hc, pairJoint_right hP hQ hc⟩

/-- The product of two commuting projections reads as the conjunction of their bits. -/
theorem joint_and (hP : Projection P) (hQ : Projection Q) (hc : Commute P Q) :
    ∃ J : Joint (Bool × Bool) d, Reads J P Prod.fst ∧ Reads J Q Prod.snd ∧
      Reads J (P * Q) (fun o => o.1 && o.2) := by
  obtain ⟨J, hp, hq⟩ := joint_pair hP hQ hc
  refine ⟨J, hp, hq, ?_⟩
  rintro ⟨a, b⟩
  rw [mul_assoc, hq]
  cases a <;> cases b <;> simp [hp (⟨_, _⟩ : Bool × Bool)]

/-- On the affirmative outcome of the second projection, the bit of the first is forced. -/
theorem joint_separate (hP : Projection P) (hQ : Projection Q) (flip : Bool)
    (hz : (if flip then 1 - P else P) * Q = 0) :
    ∃ J : Joint (Bool × Bool) d, Reads J P (fun o => if o.2 then flip else o.1) ∧
      Reads J Q Prod.snd := by
  have hpq : P * Q = if flip then Q else 0 := by
    cases flip
    · exact hz
    · exact inclusion_of_zero hz
  have hqp : Q * P = if flip then Q else 0 := by
    have h := congrArg star hpq
    cases flip <;>
      simpa only [Bool.false_eq_true, ite_false, ite_true, star_mul,
        hP.selfAdjoint, hQ.selfAdjoint, star_zero] using h
  obtain ⟨J, hp, hq⟩ := joint_pair hP hQ (show Commute P Q from hpq.trans hqp.symm)
  refine ⟨J, ?_, hq⟩
  intro o
  cases ho : o.2
  · simpa only [ho, Bool.false_eq_true, ite_false] using hp o
  · have hq' : Q * J.Y o = J.Y o := by simpa only [ho, ite_true] using hq o
    calc
      P * J.Y o = (P * Q) * J.Y o := by rw [mul_assoc, hq']
      _ = _ := by cases flip <;> simp [hpq, hq', ho]

private theorem binary_sign_sq {X : Mat d} (hX : Projection X) :
    (2 * X - 1) * (2 * X - 1) = 1 := by
  calc
    _ = 1 + 4 * (X * X - X) := by noncomm_ring
    _ = _ := by simp [hX.idempotent]

private theorem mul_eq_of_involution {A : Type*} [Monoid A] {X Y Z : A}
    (hx : X * X = 1) (h : X * Y = Z) : Y = X * Z := by
  calc
    Y = (X * X) * Y := by rw [hx, one_mul]
    _ = X * Z := by rw [mul_assoc, h]

private theorem binary_sign_mul {X M : Mat d} {b : Bool}
    (h : X * M = if b then M else 0) : (2 * X - 1) * M = signed (!b) M := by
  rw [sub_mul, one_mul, mul_assoc, h]
  cases b <;> simp [signed, two_mul]

private theorem read_of_binary_sign {X M : Mat d} {b : Bool}
    (h : (2 * X - 1) * M = signed (!b) M) : X * M = if b then M else 0 := by
  calc
    X * M = (1 / 2 : ℝ) • ((2 * X - 1) * M + M) := by
      rw [sub_mul, one_mul, mul_assoc, two_mul]
      module
    _ = _ := by
      rw [h]
      cases b
      · simp [signed]
      · simp only [Bool.not_true, signed, Bool.false_eq_true, ite_false, ite_true]
        module

/-- A fixed product sign determines the third Boolean bit on a commuting pair question. -/
theorem joint_parity (hP : Projection P) (hQ : Projection Q) (hc : Commute P Q)
    (R : Mat d) (b : Bool) (h : (2 * P - 1) * (2 * Q - 1) * (2 * R - 1) = signed b 1) :
    ∃ J : Joint (Bool × Bool) d, Reads J P Prod.fst ∧ Reads J Q Prod.snd ∧
      Reads J R (fun o => !(Bool.xor (Bool.xor (!o.1) (!o.2)) b)) := by
  obtain ⟨J, hp, hq⟩ := joint_pair hP hQ hc
  have h₁ : (2 * Q - 1) * (2 * R - 1) = (2 * P - 1) * signed b 1 :=
    mul_eq_of_involution (binary_sign_sq hP) (by simpa only [mul_assoc] using h)
  have h₂ : 2 * R - 1 = (2 * Q - 1) * ((2 * P - 1) * signed b 1) :=
    mul_eq_of_involution (binary_sign_sq hQ) h₁
  refine ⟨J, hp, hq, ?_⟩
  rintro ⟨a, c⟩
  apply read_of_binary_sign
  have ha := binary_sign_mul (hp (a, c))
  have hc' := binary_sign_mul (hq (a, c))
  rw [h₂]
  simp only [mul_assoc] at *
  cases a <;> cases c <;> cases b <;> simp [signed, ha, hc']

#print axioms joint_pair
#print axioms joint_and
#print axioms joint_separate
#print axioms joint_parity

end
end Networks.Dove
