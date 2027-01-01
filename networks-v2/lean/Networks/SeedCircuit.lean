import Networks.MatrixClock

/-! Boolean projection circuits and their Frobenius error bound. -/

namespace Networks.SeedCircuit

open Networks.MatrixClock
open scoped Matrix Matrix.Norms.Frobenius

/-- Parent labels use the order in which the factors occur from left to right. -/
inductive Gate (m : ℕ) where
  | input (i : Fin m)
  | const (b : Bool)
  | unary (f : Bool → Bool) (a : ℕ)
  | binary (f : Bool → Bool → Bool) (a b : ℕ)

namespace Gate

variable {m : ℕ}

abbrev not (a : ℕ) : Gate m := .unary Bool.not a
abbrev and (a b : ℕ) : Gate m := .binary Bool.and a b
abbrev or (a b : ℕ) : Gate m := .binary Bool.or a b

def parents : Gate m → List ℕ
  | .input _ | .const _ => []
  | .unary _ a => [a]
  | .binary _ a b => [a, b]

def eval (x : Fin m → Bool) (v : ℕ → Bool) : Gate m → Bool
  | .input i => x i
  | .const b => b
  | .unary f a => f (v a)
  | .binary f a b => f (v a) (v b)

theorem eval_congr (g : Gate m) (x : Fin m → Bool) {v w : ℕ → Bool}
    (h : ∀ j ∈ g.parents, v j = w j) : g.eval x v = g.eval x w := by
  cases g with
  | input i => rfl
  | const b => rfl
  | unary f a => exact congrArg f (h a (by simp [parents]))
  | binary f a b =>
    dsimp [eval]
    rw [h a (by simp [parents]), h b (by simp [parents])]

@[simp] theorem length_parents_le (g : Gate m) : g.parents.length ≤ 2 := by
  cases g <;> simp [parents]

end Gate

structure Circuit (m : ℕ) where
  n : ℕ
  gate : Fin n → Gate m
  ordered : ∀ i j, j ∈ (gate i).parents → j < i.val

namespace Circuit

variable {m : ℕ} (C : Circuit m)

def eval (C : Circuit m) (x : Fin m → Bool) (i : Fin C.n) : Bool :=
  (C.gate i).eval x fun j =>
    if h : j ∈ (C.gate i).parents then
      eval C x ⟨j, (C.ordered i j h).trans i.isLt⟩
    else false
termination_by i.val
decreasing_by exact C.ordered i j h

def value (x : Fin m → Bool) (j : ℕ) : Bool :=
  if h : j < C.n then C.eval x ⟨j, h⟩ else false

@[simp] theorem value_fin (x : Fin m → Bool) (i : Fin C.n) :
    C.value x i.val = C.eval x i := by
  simp [value, i.isLt]

theorem eval_eq (x : Fin m → Bool) (i : Fin C.n) :
    C.eval x i = (C.gate i).eval x (C.value x) := by
  rw [eval]
  refine (C.gate i).eval_congr x fun j hj => ?_
  simp [hj, value, (C.ordered i j hj).trans i.isLt]

end Circuit

noncomputable section

variable {N : ℕ}

def choice (P : Mat N) (b : Bool) : Mat N := if b then P else 1 - P

theorem choice_projection {P : Mat N} (hP : Capacity.Edge.IsProjection P) (b : Bool) :
    Capacity.Edge.IsProjection (choice P b) := by
  cases b
  · simpa [choice] using Capacity.Edge.complement_projection P hP
  · simpa [choice] using hP

theorem choice_commutator (P Q : Mat N) (s t : Bool) :
    ‖choice P s * choice Q t - choice Q t * choice P s‖ = ‖P * Q - Q * P‖ := by
  cases s <;> cases t <;> simp only [choice, Bool.false_eq_true, ite_false, ite_true]
  · congr 1
    noncomm_ring
  · rw [show (1 - P) * Q - Q * (1 - P) = -(P * Q - Q * P) by noncomm_ring, norm_neg]
  · rw [show P * (1 - Q) - (1 - Q) * P = -(P * Q - Q * P) by noncomm_ring, norm_neg]

private theorem norm_sub_bit (P : Mat N) (b : Bool) :
    ‖P - (if b then 1 else 0)‖ = ‖1 - choice P b‖ := by
  cases b
  · simp [choice]
  · simpa [choice] using norm_sub_rev P 1

namespace Circuit

variable {m : ℕ} (C : Circuit m)

def wire (Z : Fin C.n → Mat N) (j : ℕ) : Mat N :=
  if h : j < C.n then Z ⟨j, h⟩ else 0

@[simp] theorem wire_fin (Z : Fin C.n → Mat N) (i : Fin C.n) : C.wire Z i.val = Z i := by
  simp [wire, i.isLt]

def correct (x : Fin m → Bool) (Z : Fin C.n → Mat N) (j : ℕ) : Mat N :=
  choice (C.wire Z j) (C.value x j)

/-- The gate test at the actual Boolean input values. The first factor selects the wrong output. -/
def residual (x : Fin m → Bool) (Z : Fin C.n → Mat N) (i : Fin C.n) : Mat N :=
  (1 - C.correct x Z i.val) * (((C.gate i).parents.map (C.correct x Z)).prod)

end Circuit

private def prod (B : ℕ → Mat N) (l : List ℕ) : Mat N := (l.map B).prod

private theorem contraction_prod {B : ℕ → Mat N} (hB : ∀ j, Contraction (B j))
    (l : List ℕ) : Contraction (prod B l) := by
  induction l with
  | nil => exact contraction_one
  | cons a l ih => exact (hB a).mul ih

private theorem norm_le_sub_add (X Y : Mat N) : ‖X‖ ≤ ‖X - Y‖ + ‖Y‖ := by
  simpa only [sub_add_cancel] using norm_add_le (X - Y) Y

/-- Move a specified factor to the front, retaining each other label. -/
private theorem bring_first {B : ℕ → Mat N} (hB : ∀ j, Contraction (B j))
    {e : ℝ} (he : 0 ≤ e) (hcomm : ∀ i j, ‖B i * B j - B j * B i‖ ≤ e)
    {j : ℕ} {l : List ℕ} (hj : j ∈ l) :
    ∃ r : List ℕ, r.length ≤ l.length ∧ (∀ k ∈ l, k ≠ j → k ∈ r) ∧
      ‖prod B l - B j * prod B r‖ ≤ (l.length : ℝ) * e := by
  induction l with
  | nil => simp at hj
  | cons a l ih =>
    by_cases ha : j = a
    · subst a
      refine ⟨l, by simp, ?_, ?_⟩
      · intro k hk hkj
        exact (List.mem_cons.mp hk).resolve_left hkj
      · change ‖B j * prod B l - B j * prod B l‖ ≤ ((j :: l).length : ℝ) * e
        simpa using mul_nonneg (by positivity : 0 ≤ ((j :: l).length : ℝ)) he
    · obtain ⟨r, hr, hmem, hmove⟩ := ih ((List.mem_cons.mp hj).resolve_left ha)
      refine ⟨a :: r, by simpa using hr, ?_, ?_⟩
      · intro k hk hkj
        rcases List.mem_cons.mp hk with rfl | hk
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem a (hmem k hk hkj)
      · change ‖B a * prod B l - B j * (B a * prod B r)‖ ≤ ((a :: l).length : ℝ) * e
        have hs : B a * prod B l - B j * (B a * prod B r) =
            B a * (prod B l - B j * prod B r) + (B a * B j - B j * B a) * prod B r := by
          noncomm_ring
        rw [hs, List.length_cons, Nat.cast_succ, add_mul, one_mul]
        exact (norm_add_le _ _).trans (add_le_add
          ((mul_left_le (hB a) _).trans hmove)
          ((mul_right_le (contraction_prod hB r) _).trans (hcomm a j)))

private theorem bring_parents {B : ℕ → Mat N} (hB : ∀ j, Capacity.Edge.IsProjection (B j))
    {e : ℝ} (he : 0 ≤ e) (hcomm : ∀ i j, ‖B i * B j - B j * B i‖ ≤ e)
    {p l : List ℕ} (hlen : p.length ≤ 2) (hmem : ∀ j ∈ p, j ∈ l) :
    ∃ r, ‖prod B l - prod B p * prod B r‖ ≤ 2 * (l.length : ℝ) * e := by
  let hc : ∀ j, Contraction (B j) := fun j => contraction_projection (hB j)
  have he' : 0 ≤ (l.length : ℝ) * e := mul_nonneg (by positivity) he
  cases p with
  | nil =>
    refine ⟨l, ?_⟩
    simpa [prod] using (show 0 ≤ 2 * (l.length : ℝ) * e by positivity)
  | cons a p =>
    obtain ⟨r, hr, hrmem, hmove⟩ := bring_first hc he hcomm (hmem a (by simp))
    cases p with
    | nil =>
      refine ⟨r, ?_⟩
      have h := hmove.trans (show (l.length : ℝ) * e ≤ 2 * (l.length : ℝ) * e by linarith)
      simpa [prod] using h
    | cons b p =>
      have hp : p = [] := by
        cases p with
        | nil => rfl
        | cons c p => simp at hlen
      subst p
      by_cases hab : b = a
      · subst b
        refine ⟨r, ?_⟩
        have h := hmove.trans (show (l.length : ℝ) * e ≤ 2 * (l.length : ℝ) * e by linarith)
        simpa [prod, (hB a).2] using h
      · have hb : b ∈ r := hrmem b (hmem b (by simp)) hab
        obtain ⟨s, _, _, hmove'⟩ := bring_first hc he hcomm hb
        refine ⟨s, ?_⟩
        let X := B a * prod B r
        let Y := B a * (B b * prod B s)
        have hY : ‖X - Y‖ ≤ (l.length : ℝ) * e := by
          dsimp [X, Y]
          rw [← mul_sub]
          exact (mul_left_le (hc a) _).trans (hmove'.trans
            (mul_le_mul_of_nonneg_right (by exact_mod_cast hr) he))
        have hdist : ‖prod B l - Y‖ ≤ 2 * (l.length : ℝ) * e := by
          rw [← sub_add_sub_cancel (prod B l) X Y]
          refine (norm_add_le _ _).trans ((add_le_add hmove hY).trans ?_)
          ring_nf
          exact le_rfl
        simpa [prod, Y, mul_assoc] using hdist

private def prefixProduct (B : ℕ → Mat N) (t : ℕ) : Mat N := prod B (List.range t).reverse

@[simp] private theorem prefix_zero (B : ℕ → Mat N) : prefixProduct B 0 = 1 := rfl

private theorem prefix_succ (B : ℕ → Mat N) (t : ℕ) :
    prefixProduct B (t + 1) = B t * prefixProduct B t := by
  simp [prefixProduct, prod, List.range_succ]

private theorem filtered_gate {B : ℕ → Mat N} (hB : ∀ j, Capacity.Edge.IsProjection (B j))
    {e : ℝ} (he : 0 ≤ e) (hcomm : ∀ i j, ‖B i * B j - B j * B i‖ ≤ e)
    (t : ℕ) (p : List ℕ) (hlen : p.length ≤ 2) (hlt : ∀ j ∈ p, j < t)
    (hrow : ‖(1 - B t) * prod B p‖ ≤ e) :
    ‖(1 - B t) * prefixProduct B t‖ ≤ (2 * (t : ℝ) + 1) * e := by
  let l := (List.range t).reverse
  let W := 1 - B t
  obtain ⟨r, hr⟩ := bring_parents hB he hcomm (l := l) hlen (by simpa [l] using hlt)
  have hdist : ‖W * prod B l - W * (prod B p * prod B r)‖ ≤ 2 * (t : ℝ) * e := by
    rw [← mul_sub]
    exact (mul_left_le (contraction_complement (hB t)) _).trans (by simpa [l] using hr)
  have htest : ‖W * (prod B p * prod B r)‖ ≤ e := by
    rw [← mul_assoc]
    exact (mul_right_le (contraction_prod (fun j => contraction_projection (hB j)) r) _).trans hrow
  exact (norm_le_sub_add _ _).trans ((add_le_add hdist htest).trans (by ring_nf; exact le_rfl))

private theorem prefix_loss {B : ℕ → Mat N} {e : ℝ} (t : ℕ)
    (h : ∀ j < t, ‖(1 - B j) * prefixProduct B j‖ ≤ (2 * (j : ℝ) + 1) * e) :
    ‖1 - prefixProduct B t‖ ≤ (t : ℝ)^2 * e := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hp : ‖1 - prefixProduct B t‖ ≤ (t : ℝ)^2 * e := ih (fun j hj => h j (by omega))
    have hstep : 1 - prefixProduct B (t + 1) =
        (1 - prefixProduct B t) + (1 - B t) * prefixProduct B t := by
      rw [prefix_succ]
      noncomm_ring
    rw [hstep, Nat.cast_succ]
    exact (norm_add_le _ _).trans ((add_le_add hp (h t (by omega))).trans (by ring_nf; exact le_rfl))

namespace Circuit

variable {m : ℕ} (C : Circuit m)

/-- Each correct-output error is quadratic in its wire index, regardless of circuit depth. -/
theorem eval_error (x : Fin m → Bool) (Z : Fin C.n → Mat N)
    (hZ : ∀ i, Capacity.Edge.IsProjection (Z i)) {e : ℝ} (he : 0 ≤ e)
    (hcomm : ∀ i j, ‖Z i * Z j - Z j * Z i‖ ≤ e)
    (hrow : ∀ i, ‖C.residual x Z i‖ ≤ e) (i : Fin C.n) :
    ‖Z i - (if C.eval x i then 1 else 0)‖ ≤ ((i.val : ℝ) + 1)^2 * e := by
  let B := C.correct x Z
  have hw (j : ℕ) : Capacity.Edge.IsProjection (C.wire Z j) := by
    unfold wire
    split
    · exact hZ _
    · exact ⟨by simp, by simp⟩
  have hB (j : ℕ) : Capacity.Edge.IsProjection (B j) := choice_projection (hw j) _
  have hc (j k : ℕ) : ‖B j * B k - B k * B j‖ ≤ e := by
    dsimp [B, correct]
    rw [choice_commutator]
    unfold wire
    split <;> split
    · exact hcomm _ _
    all_goals simpa using he
  have hfiltered (t : ℕ) (ht : t < C.n) :
      ‖(1 - B t) * prefixProduct B t‖ ≤ (2 * (t : ℝ) + 1) * e :=
    filtered_gate hB he hc t (C.gate ⟨t, ht⟩).parents (Gate.length_parents_le _)
      (C.ordered ⟨t, ht⟩) (hrow ⟨t, ht⟩)
  have hprefix := prefix_loss i.val (fun j hj => hfiltered j (hj.trans i.isLt))
  let W := 1 - B i.val
  have hdist : ‖W - W * prefixProduct B i.val‖ ≤ (i.val : ℝ)^2 * e := by
    rw [show W - W * prefixProduct B i.val = W * (1 - prefixProduct B i.val) by noncomm_ring]
    exact (mul_left_le (contraction_complement (hB i.val)) _).trans hprefix
  have hbit : ‖Z i - (if C.eval x i then 1 else 0)‖ = ‖W‖ := by
    simpa [W, B, correct] using norm_sub_bit (Z i) (C.eval x i)
  rw [hbit]
  exact (norm_le_sub_add _ _).trans
    ((add_le_add hdist (hfiltered i.val i.isLt)).trans (by ring_nf; exact le_rfl))

/-- A bound common to all wires of a finite circuit. -/
theorem eval_error_uniform (x : Fin m → Bool) (Z : Fin C.n → Mat N)
    (hZ : ∀ i, Capacity.Edge.IsProjection (Z i)) {e : ℝ} (he : 0 ≤ e)
    (hcomm : ∀ i j, ‖Z i * Z j - Z j * Z i‖ ≤ e)
    (hrow : ∀ i, ‖C.residual x Z i‖ ≤ e) (i : Fin C.n) :
    ‖Z i - (if C.eval x i then 1 else 0)‖ ≤ ((C.n : ℝ) + 1)^2 * e := by
  refine (C.eval_error x Z hZ he hcomm hrow i).trans (mul_le_mul_of_nonneg_right ?_ he)
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right i.isLt.le 1) 2

end Circuit
end
end Networks.SeedCircuit
