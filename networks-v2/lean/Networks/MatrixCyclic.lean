import Networks.Packed
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Data.Matrix.Block
import Mathlib.Algebra.FreeAlgebra

/-! Exact cyclic packing of a perfect game into the three letters of a window. -/

noncomputable section

namespace Networks.MatrixCyclic

open Matrix Capacity
open scoped Matrix Fin.NatCast

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}

private def inclusion (s : Fin M) : Matrix (ι × Fin M) ι ℝ :=
  fun i j => if i = (j, s) then 1 else 0

private theorem mul_inclusion (s : Fin M) (X : Matrix β (ι × Fin M) ℝ) :
    X * inclusion s = X.submatrix id (fun j => (j, s)) := by
  ext i j
  simp [Matrix.mul_apply, inclusion, mul_ite]

private theorem inclusion_adjoint_mul (s : Fin M) (X : Matrix (ι × Fin M) β ℝ) :
    (inclusion s)ᴴ * X = X.submatrix (fun i => (i, s)) id := by
  ext i j
  simp [Matrix.mul_apply, inclusion, ite_mul]

private theorem inclusion_mul_apply (s : Fin M) (X : Matrix ι β ℝ)
    (i : ι) (u : Fin M) (j : β) :
    (inclusion (ι := ι) s * X) (i, u) j = if u = s then X i j else 0 := by
  by_cases h : u = s <;> simp [Matrix.mul_apply, inclusion, Prod.mk.injEq, ite_mul, h]

private theorem inclusion_gram (s t : Fin M) :
    (inclusion (ι := ι) s)ᴴ * inclusion (ι := ι) t = if s = t then 1 else 0 := by
  rw [inclusion_adjoint_mul]
  by_cases h : s = t <;> ext i j <;> simp [inclusion, Matrix.one_apply, h]

private theorem stored_mul_inclusion (A : Fin M → Matrix ι ι ℝ) (s : Fin M) :
    blockDiagonal A * inclusion s = inclusion s * A s := by
  rw [mul_inclusion]
  apply Matrix.ext
  rintro ⟨i,u⟩ j
  rw [inclusion_mul_apply]
  by_cases h : u = s <;> simp [blockDiagonal_apply, h]

private def backward [NeZero M] : Equiv.Perm (ι × Fin M) :=
  Equiv.prodCongr (Equiv.refl ι) ((Equiv.addRight (1 : Fin M)).symm)

private def shift [NeZero M] : Matrix (ι × Fin M) (ι × Fin M) ℝ :=
  (backward (ι := ι) (M := M)).permMatrix ℝ

private theorem shift_unitary [NeZero M] :
    (shift (ι := ι) (M := M))ᴴ * shift = 1 := by
  rw [shift, conjTranspose_permMatrix, ← permMatrix_mul, mul_inv_cancel, permMatrix_one]

private theorem shift_mul_inclusion [NeZero M] (s : Fin M) :
    shift * inclusion (ι := ι) s = inclusion (s + 1) := by
  rw [shift, PEquiv.toMatrix_toPEquiv_mul]
  ext i j
  have h : backward i = (j, s) ↔ i = (j, s + 1) := by
    rw [← Equiv.eq_symm_apply]
    rfl
  simp [inclusion, h]

private theorem shift_pow_mul_inclusion [NeZero M] (i : ℕ) :
    shift ^ i * inclusion (ι := ι) (0 : Fin M) = inclusion (i : Fin M) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', Matrix.mul_assoc, ih, shift_mul_inclusion, Nat.cast_succ]

private theorem projection_from_isometry {V : Matrix (ι × Fin M) ι ℝ}
    (hV : Vᴴ * V = 1) : Edge.IsProjection (V * Vᴴ) := by
  constructor
  · have hs : (V * Vᴴ)ᴴ = V * Vᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
    exact hs
  · calc
      _ = V * ((Vᴴ * V) * Vᴴ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hV, Matrix.one_mul]

private theorem packed_block {s : Fin M} {V : Matrix (ι × Fin M) ι ℝ}
    {B J : Matrix (ι × Fin M) (ι × Fin M) ℝ}
    (hB : B = V * Vᴴ) {i : ℕ} (hi : J ^ i * V = inclusion s)
    (A : Fin M → Matrix ι ι ℝ) :
    B * (Jᴴ) ^ i * blockDiagonal A * J ^ i * B = V * A s * Vᴴ := by
  have hright : J ^ i * B = inclusion s * Vᴴ := by
    rw [hB, ← Matrix.mul_assoc, hi]
  have hleft : B * (Jᴴ) ^ i = V * (inclusion s)ᴴ := by
    have h := congrArg Matrix.conjTranspose hright
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_pow] at h
    simpa [hB, conjTranspose_mul] using h
  have hgram : (inclusion (ι := ι) s)ᴴ * inclusion (ι := ι) s = 1 := by
    simp only [inclusion_gram, ite_true]
  calc
    _ = (B * (Jᴴ) ^ i) * (blockDiagonal A * (J ^ i * B)) := by
      simp only [Matrix.mul_assoc]
    _ = V * ((inclusion s)ᴴ * (blockDiagonal A * inclusion s)) * Vᴴ := by
      rw [hleft, hright]
      simp only [Matrix.mul_assoc]
    _ = V * A s * Vᴴ := by rw [stored_mul_inclusion, ← Matrix.mul_assoc (inclusion s)ᴴ,
      hgram, one_mul]

private def duplicate (k r : ℕ) :
    Matrix (Fin k) (Fin k) ℝ →+* Matrix (Fin k × Fin r) (Fin k × Fin r) ℝ :=
  (blockDiagonalRingHom (Fin k) (Fin r) ℝ).comp
    (Pi.constRingHom (Fin r) (Matrix (Fin k) (Fin k) ℝ))

private theorem duplicate_projection {k r : ℕ} {P : Matrix (Fin k) (Fin k) ℝ}
    (hP : Edge.IsProjection P) : Edge.IsProjection (duplicate k r P) := by
  constructor
  · change (blockDiagonal (fun _ : Fin r => P))ᵀ = blockDiagonal (fun _ : Fin r => P)
    simp only [blockDiagonal_transpose, hP.1]
  · rw [← map_mul, hP.2]

private def slot {q : ℕ} (h : 16 * q ≤ M) (p : Fin q × Fin 16) : Fin M :=
  ⟨16 * p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩

private theorem slot_injective {q : ℕ} (h : 16 * q ≤ M) :
    Function.Injective (slot h) := by
  intro p p' hp
  have hv := congrArg Fin.val hp
  change 16 * p.1.val + p.2.val = 16 * p'.1.val + p'.2.val at hv
  have := p.2.isLt
  have := p'.2.isLt
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

private theorem reindex_adjoint {α δ : Type*} [Fintype α] [Fintype δ] (e : α ≃ δ)
    (X : Matrix α α ℝ) :
    (reindexRingEquiv ℝ e X)ᴴ = reindexRingEquiv ℝ e Xᴴ := rfl

private theorem reindex_projection {α δ : Type*} [Fintype α] [Fintype δ] (e : α ≃ δ)
    {X : Matrix α α ℝ} (hX : Edge.IsProjection X) :
    Edge.IsProjection (reindexRingEquiv ℝ e X) := by
  constructor
  · change reindexRingEquiv ℝ e Xᵀ = reindexRingEquiv ℝ e X
    rw [hX.1]
  · rw [← map_mul, hX.2]

private theorem reindex_trace {α δ : Type*} [Fintype α] [Fintype δ] (e : α ≃ δ)
    (X : Matrix α α ℝ) :
    (reindexRingEquiv ℝ e X).trace = X.trace := by
  unfold Matrix.trace
  exact e.symm.sum_comp (fun j => X j j)

/-- The printed rows of the local test and the exact trace of its claim. -/
structure IsPacking (F : FiniteGame 16) (M d : ℕ)
    (B D J : Matrix (Fin (M * d)) (Fin (M * d)) ℝ) : Prop where
  claim_projection : Edge.IsProjection B
  stored_projection : Edge.IsProjection D
  shift_unitary : Jᴴ * J = 1
  separation : ∀ i : ℕ, 0 < i → i < M → B * J ^ i * B = 0
  completeness : ∀ x, (∑ b, Packed.answer F B D J x b) = B
  loss : ∀ t, ∀ ab ∈ F.losing t,
    Packed.answer F B D J (F.question (t, false)) ab.1 *
      Packed.answer F B D J (F.question (t, true)) ab.2 = 0
  trace_eq : B.trace = (d : ℝ)
  trace_ratio : B.trace / (M * d : ℕ) = 1 / (M : ℝ)

/-- Pack an exact strategy into M slots, with r identical copies in each slot. -/
theorem pack (F : FiniteGame 16) {M k r : ℕ}
    (hM : 0 < M) (hslots : 16 * F.questions ≤ M) (hk : 0 < k) (hr : 0 < r)
    (P : Fin F.questions → Fin 16 → Matrix (Fin k) (Fin k) ℝ)
    (hP : ∀ x b, Edge.IsProjection (P x b))
    (hs : ∀ x, (∑ b, P x b) = 1)
    (hl : ∀ t, ∀ ab ∈ F.losing t,
      P (F.question (t, false)) ab.1 * P (F.question (t, true)) ab.2 = 0) :
    ∃ B D J : Matrix (Fin (M * (r * k))) (Fin (M * (r * k))) ℝ,
      IsPacking F M (r * k) B D J := by
  classical
  let : NeZero M := ⟨Nat.ne_of_gt hM⟩
  let A : Fin M → Matrix (Fin k × Fin r) (Fin k × Fin r) ℝ :=
    Function.extend (slot hslots) (fun p => duplicate k r (P p.1 p.2)) (fun _ => 0)
  have hA (x : Fin F.questions) (b : Fin 16) :
      A (slot hslots (x, b)) = duplicate k r (P x b) :=
    (slot_injective hslots).extend_apply _ _ _
  have hAp (s : Fin M) : Edge.IsProjection (A s) := by
    by_cases h : ∃ p, slot hslots p = s
    · obtain ⟨⟨x,b⟩, rfl⟩ := h
      rw [hA]
      exact duplicate_projection (hP x b)
    · rw [show A s = 0 from Function.extend_apply' _ _ _ h]
      exact ⟨transpose_zero, mul_zero _⟩
  let V : Matrix ((Fin k × Fin r) × Fin M) (Fin k × Fin r) ℝ := inclusion 0
  let B := V * Vᴴ
  let D := blockDiagonal A
  let J : Matrix ((Fin k × Fin r) × Fin M) ((Fin k × Fin r) × Fin M) ℝ := shift
  let e : (Fin k × Fin r) × Fin M ≃ Fin (M * (r * k)) :=
    (Equiv.prodComm _ _).trans
      ((Equiv.prodCongr (Equiv.refl _) ((Equiv.prodComm _ _).trans finProdFinEquiv)).trans
        finProdFinEquiv)
  let R := reindexRingEquiv ℝ e
  have hV : Vᴴ * V = 1 := by simp only [V, inclusion_gram, ite_true]
  have hB := projection_from_isometry hV
  have hD : Edge.IsProjection D := by
    constructor
    · simp [D, blockDiagonal_transpose, funext fun s => (hAp s).1]
    · change blockDiagonal A * blockDiagonal A = blockDiagonal A
      rw [← blockDiagonal_mul]
      exact congrArg blockDiagonal (funext fun s => (hAp s).2)
  have hpow (i : ℕ) : J ^ i * V = inclusion (i : Fin M) := shift_pow_mul_inclusion i
  have hRJ : (R J)ᴴ = R Jᴴ := reindex_adjoint e J
  have heff (x : Fin F.questions) (b : Fin 16) :
      Packed.answer F (R B) (R D) (R J) x b = R (V * duplicate k r (P x b) * Vᴴ) := by
    have hi : ((16 * x.val + b.val : ℕ) : Fin M) = slot hslots (x, b) :=
      Fin.natCast_eq_mk (slot hslots (x,b)).isLt
    have h := packed_block (B := B) (J := J) (V := V) rfl
      ((hpow (16 * x.val + b.val)).trans (congrArg inclusion hi)) A
    rw [hA] at h
    simpa only [Packed.answer, Packed.effect, map_mul, map_pow, ← hRJ]
      using congrArg R h
  refine ⟨R B, R D, R J, reindex_projection e hB, reindex_projection e hD, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [hRJ, ← map_mul]
    change R (shiftᴴ * shift) = 1
    rw [shift_unitary, map_one]
  · intro i hi0 hiM
    have hi : (0 : Fin M) ≠ (i : Fin M) := by
      rw [Fin.natCast_eq_mk hiM]
      intro h
      have hv := congrArg Fin.val h
      have hz : (0 : Fin M).val = 0 := Fin.val_zero M
      rw [hz] at hv
      exact hi0.ne' hv.symm
    have hgram : Vᴴ * inclusion (ι := Fin k × Fin r) (i : Fin M) = 0 := by
      dsimp only [V]
      rw [inclusion_gram, ite_eq_right hi]
    have hzero : B * J ^ i * B = 0 := by
      calc
        _ = V * (Vᴴ * (J ^ i * V)) * Vᴴ := by simp only [B, Matrix.mul_assoc]
        _ = 0 := by rw [hpow i, hgram, Matrix.mul_zero, Matrix.zero_mul]
    simpa only [map_mul, map_pow, map_zero] using congrArg R hzero
  · intro x
    simp only [heff]
    rw [← map_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, ← map_sum, hs, map_one,
      Matrix.mul_one]
  · intro t ab hab
    rw [heff, heff, ← map_mul]
    have hlocal :
        (V * duplicate k r (P (F.question (t, false)) ab.1) * Vᴴ) *
        (V * duplicate k r (P (F.question (t, true)) ab.2) * Vᴴ) = 0 := by
      calc
        _ = V * (duplicate k r (P (F.question (t, false)) ab.1) * (Vᴴ * V) *
            duplicate k r (P (F.question (t, true)) ab.2)) * Vᴴ := by
          simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hV, Matrix.mul_one, ← map_mul, hl t ab hab, map_zero,
          Matrix.mul_zero, Matrix.zero_mul]
    rw [hlocal, map_zero]
  · rw [reindex_trace]
    change (V * Vᴴ).trace = _
    rw [trace_mul_comm, hV, trace_one]
    simp [Fintype.card_prod, Nat.mul_comm]
  · rw [reindex_trace]
    change (V * Vᴴ).trace / (M * (r * k) : ℕ) = _
    rw [trace_mul_comm, hV, trace_one]
    push_cast
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    field_simp

/-- A perfect game has exact cyclic witnesses in every positive amplification
of a single finite strategy dimension. -/
theorem perfect_packing (F : FiniteGame 16) (h : F.Perfect) {M : ℕ}
    (hM : 0 < M) (hslots : 16 * F.questions ≤ M) :
    ∃ k : ℕ, 0 < k ∧ ∀ r : ℕ, 0 < r →
      ∃ B D J : Matrix (Fin (M * (r * k))) (Fin (M * (r * k))) ℝ,
        IsPacking F M (r * k) B D J := by
  obtain ⟨k, hk, P, hp, hs, _, hl⟩ := Window.perfect_products F h
  exact ⟨k, hk, fun _ hr => pack F hM hslots hk hr P hp hs hl⟩

private theorem inclusion_cover :
    (∑ s : Fin M, inclusion (ι := ι) s * (inclusion (ι := ι) s)ᴴ) =
      (1 : Matrix (ι × Fin M) (ι × Fin M) ℝ) := by
  apply Matrix.ext
  rintro ⟨i,u⟩ ⟨j,v⟩
  simp only [Matrix.sum_apply, inclusion_mul_apply, Matrix.conjTranspose_apply,
    inclusion, Matrix.one_apply, Prod.mk.injEq]
  by_cases h : i = j <;> by_cases huv : u = v
  · subst j
    subst v
    simp
  · simp only [h, true_and, huv, and_false, ite_false]
    apply Finset.sum_eq_zero
    intro s _
    by_cases hus : u = s
    · simp [hus, show v ≠ s from fun hvs => huv (hus.trans hvs.symm)]
    · simp [hus]
  · simp [h, Ne.symm h]
  · simp [h, Ne.symm h]

private theorem adjoint_pow_mul_pow {α : Type*} [Fintype α] [DecidableEq α]
    {J : Matrix α α ℝ} (hJ : Jᴴ * J = 1) (i : ℕ) :
    (Jᴴ) ^ i * J ^ i = 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ (Jᴴ), pow_succ' J]
    calc
      _ = (Jᴴ) ^ i * ((Jᴴ * J) * J ^ i) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hJ, Matrix.one_mul, ih]

/-- Store any finite tuple of projections as in the clock packing equations.
The rectangular isometry identifies the original space with the claim.
The decoded letters act on that claim as the input projections. -/
theorem clocks_pack (hM : 0 < M) (P : Fin M → Matrix ι ι ℝ)
    (hP : ∀ i, Edge.IsProjection (P i)) :
    ∃ B D J : Matrix (ι × Fin M) (ι × Fin M) ℝ,
      ∃ V : Matrix (ι × Fin M) ι ℝ,
        Edge.IsProjection B ∧ Edge.IsProjection D ∧ Jᴴ * J = 1 ∧
        Vᴴ * V = 1 ∧ V * Vᴴ = B ∧
        (∑ i : Fin M, J ^ i.val * B * (Jᴴ) ^ i.val) = 1 ∧
        ∀ i : Fin M,
          let Z := (Jᴴ) ^ i.val * D * J ^ i.val
          B * Z = Z * B ∧ Z * V = V * P i ∧ Z * B = V * P i * Vᴴ := by
  let : NeZero M := ⟨hM.ne'⟩
  let V : Matrix (ι × Fin M) ι ℝ := inclusion 0
  let B := V * Vᴴ
  let D := blockDiagonal P
  let J : Matrix (ι × Fin M) (ι × Fin M) ℝ := shift
  have hV : Vᴴ * V = 1 := by simp only [V, inclusion_gram, ite_true]
  have hD : Edge.IsProjection D := by
    constructor
    · change (blockDiagonal P)ᵀ = blockDiagonal P
      rw [blockDiagonal_transpose]
      exact congrArg blockDiagonal (funext fun i => (hP i).1)
    · change blockDiagonal P * blockDiagonal P = blockDiagonal P
      rw [← blockDiagonal_mul]
      exact congrArg blockDiagonal (funext fun i => (hP i).2)
  have hJ : Jᴴ * J = 1 := shift_unitary
  have hpow (i : Fin M) : J ^ i.val * V = inclusion i := by
    rw [shift_pow_mul_inclusion, Fin.natCast_eq_mk i.isLt]
  have hadj (i : Fin M) : Vᴴ * (Jᴴ) ^ i.val = (inclusion i)ᴴ := by
    simpa only [conjTranspose_mul, conjTranspose_pow] using
      congrArg Matrix.conjTranspose (hpow i)
  refine ⟨B, D, J, V, projection_from_isometry hV, hD, hJ, hV, rfl, ?_, ?_⟩
  · calc
      _ = ∑ i : Fin M, (J ^ i.val * V) * (Vᴴ * (Jᴴ) ^ i.val) := by
        simp only [B, Matrix.mul_assoc]
      _ = 1 := by simp only [hpow, hadj, inclusion_cover]
  · intro i
    dsimp only
    let Z := (Jᴴ) ^ i.val * D * J ^ i.val
    change B * Z = Z * B ∧ Z * V = V * P i ∧ Z * B = V * P i * Vᴴ
    have hZV : Z * V = V * P i := by
      calc
        _ = (Jᴴ) ^ i.val * (D * (J ^ i.val * V)) := by
          simp only [Z, Matrix.mul_assoc]
        _ = (Jᴴ) ^ i.val * (inclusion i * P i) := by
          rw [hpow i, show D * inclusion i = inclusion i * P i from stored_mul_inclusion P i]
        _ = (((Jᴴ) ^ i.val * J ^ i.val) * V) * P i := by
          rw [← hpow i]
          simp only [Matrix.mul_assoc]
        _ = _ := by rw [adjoint_pow_mul_pow hJ, Matrix.one_mul]
    have hZB : Z * B = V * P i * Vᴴ := by
      change Z * (V * Vᴴ) = _
      rw [← Matrix.mul_assoc, hZV]
    have hDstar : Dᴴ = D := by simpa using hD.1
    have hBstar : Bᴴ = B := by simp only [B, conjTranspose_mul, conjTranspose_conjTranspose]
    have hPstar : (P i)ᴴ = P i := by simpa using (hP i).1
    have hZstar : Zᴴ = Z := by
      simp only [Z, conjTranspose_mul, conjTranspose_pow, conjTranspose_conjTranspose,
        hDstar, Matrix.mul_assoc]
    have hBZ : B * Z = V * P i * Vᴴ := by
      simpa only [conjTranspose_mul, conjTranspose_conjTranspose, hBstar, hPstar,
        hZstar, Matrix.mul_assoc] using congrArg Matrix.conjTranspose hZB
    exact ⟨hBZ.trans hZB.symm, hZV, hZB⟩

/-- Fin-indexed clock witnesses, with precisely the negative powers used by
the printed equations. The last two identities give the decoded projection
under the isometry and under compression by the claim. -/
theorem clocks_pack_fin {M k : ℕ} (hM : 0 < M)
    (P : Fin M → Matrix (Fin k) (Fin k) ℝ) (hP : ∀ i, Edge.IsProjection (P i)) :
    ∃ B D J : Matrix (Fin (M * k)) (Fin (M * k)) ℝ,
      ∃ V : Matrix (Fin (M * k)) (Fin k) ℝ,
        Edge.IsProjection B ∧ Edge.IsProjection D ∧ Jᴴ * J = 1 ∧
        Vᴴ * V = 1 ∧ V * Vᴴ = B ∧
        (∑ i : Fin M, J ^ i.val * B * J ^ (-(i.val : ℤ))) = 1 ∧
        ∀ i : Fin M,
          let Z := J ^ (-(i.val : ℤ)) * D * J ^ i.val
          B * Z = Z * B ∧ Z * V = V * P i ∧ Z * B = V * P i * Vᴴ := by
  obtain ⟨B, D, J, V, hB, hD, hJ, hV, hBV, hcover, hdecode⟩ := clocks_pack hM P hP
  let e : Fin k × Fin M ≃ Fin (M * k) := (Equiv.prodComm _ _).trans finProdFinEquiv
  let R := reindexRingEquiv ℝ e
  let W := V.submatrix e.symm id
  have hRJ : (R J)ᴴ = R Jᴴ := reindex_adjoint e J
  have hunit : (R J)ᴴ * R J = 1 := by rw [hRJ, ← map_mul, hJ, map_one]
  have hneg (i : ℕ) : (R J) ^ (-(i : ℤ)) = R ((Jᴴ) ^ i) := by
    rw [Matrix.zpow_neg_natCast, ← Matrix.inv_pow', Matrix.inv_eq_left_inv hunit, hRJ, map_pow]
  have hleft (X : Matrix (Fin k × Fin M) (Fin k × Fin M) ℝ) :
      R X * W = (X * V).submatrix e.symm id :=
    Matrix.submatrix_mul_equiv X V e.symm e.symm id
  have hright (X : Matrix (Fin k) (Fin k) ℝ) : W * X = (V * X).submatrix e.symm id := by
    exact Matrix.submatrix_mul_equiv V X e.symm (Equiv.refl _) id
  have hcorner (X : Matrix (Fin k) (Fin k) ℝ) : W * X * Wᴴ = R (V * X * Vᴴ) := by
    rw [hright, show Wᴴ = Vᴴ.submatrix id e.symm from conjTranspose_submatrix V _ _]
    exact Matrix.submatrix_mul_equiv (V * X) Vᴴ e.symm (Equiv.refl _) e.symm
  refine ⟨R B, R D, R J, W, reindex_projection e hB, reindex_projection e hD,
    hunit, ?_, ?_, ?_, ?_⟩
  · rw [show Wᴴ = Vᴴ.submatrix id e.symm from conjTranspose_submatrix V _ _]
    change Vᴴ.submatrix id e.symm * V.submatrix e.symm id = 1
    rw [Matrix.submatrix_mul_equiv, hV, Matrix.submatrix_id_id]
  · simpa only [Matrix.mul_one, hBV] using hcorner 1
  · simp only [hneg, ← map_pow, ← map_mul, ← map_sum, hcover, map_one]
  · intro i
    dsimp only
    have hZ : (R J) ^ (-(i.val : ℤ)) * R D * (R J) ^ i.val =
        R ((Jᴴ) ^ i.val * D * J ^ i.val) := by
      simp only [hneg, map_mul, map_pow]
    rw [hZ]
    obtain ⟨hc, hd, he⟩ := hdecode i
    refine ⟨?_, ?_, ?_⟩
    · rw [← map_mul, hc, map_mul]
    · rw [hleft, hd, hright]
    · rw [← map_mul, he, hcorner]

/-- Evaluation of a rational noncommutative polynomial intertwines the
decoded tuple with the original tuple. -/
theorem eval_intertwines {α χ : Type*} [Fintype α] [DecidableEq α]
    {V : Matrix α ι ℝ} {Z : χ → Matrix α α ℝ} {P : χ → Matrix ι ι ℝ}
    (h : ∀ i, Z i * V = V * P i) (f : FreeAlgebra ℚ χ) :
    FreeAlgebra.lift ℚ Z f * V = V * FreeAlgebra.lift ℚ P f := by
  induction f using FreeAlgebra.induction with
  | grade0 q =>
    rw [(FreeAlgebra.lift ℚ Z).commutes q, (FreeAlgebra.lift ℚ P).commutes q]
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one]
  | grade1 i =>
    simpa only [FreeAlgebra.lift_ι_apply] using h i
  | mul a b ha hb =>
    simp only [map_mul, Matrix.mul_assoc, hb, ← Matrix.mul_assoc _ V, ha]
  | add a b ha hb =>
    simp only [map_add, Matrix.add_mul, Matrix.mul_add, ha, hb]

/-- Every equation satisfied by the input projections vanishes after
evaluation of the decoded projections and right multiplication by the claim. -/
theorem eval_mul_claim_eq_zero {α χ : Type*} [Fintype α] [DecidableEq α]
    {V : Matrix α ι ℝ} {B : Matrix α α ℝ}
    {Z : χ → Matrix α α ℝ} {P : χ → Matrix ι ι ℝ}
    (hB : V * Vᴴ = B) (h : ∀ i, Z i * V = V * P i) {f : FreeAlgebra ℚ χ}
    (hf : FreeAlgebra.lift ℚ P f = 0) : FreeAlgebra.lift ℚ Z f * B = 0 := by
  rw [← hB, ← Matrix.mul_assoc, eval_intertwines h, hf, Matrix.mul_zero, Matrix.zero_mul]

/-- An input projection pinned to a scalar stays pinned on the claim. -/
theorem scalar_pin {α : Type*} [Fintype α] [DecidableEq α]
    {V : Matrix α ι ℝ} {B Z : Matrix α α ℝ} {P : Matrix ι ι ℝ}
    (hB : V * Vᴴ = B) (h : Z * V = V * P) {a : ℝ} (ha : P = a • 1) :
    (Z - a • 1) * B = 0 := by
  rw [← hB, ← Matrix.mul_assoc, Matrix.sub_mul, h, ha, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.one_mul, sub_self, Matrix.zero_mul]

end Networks.MatrixCyclic

#print axioms Networks.MatrixCyclic.perfect_packing
#print axioms Networks.MatrixCyclic.clocks_pack
#print axioms Networks.MatrixCyclic.clocks_pack_fin
#print axioms Networks.MatrixCyclic.eval_mul_claim_eq_zero
#print axioms Networks.MatrixCyclic.scalar_pin
