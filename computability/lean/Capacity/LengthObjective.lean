import Capacity.LengthMat
import Capacity.LengthDet

/-! Exact rational comparison of the objective on a pair of finite factors. -/

noncomputable section
namespace Capacity.LengthGrid
open Matrix

private theorem factor_computable {A : Type} [Primcodable A] {n : A → ℕ}
    (hn : Computable n) {u : A → List QCode} (hu : Computable u) :
    MatrixComputable (fun a => factor (n a) (u a)) := by
  refine ⟨fun p => (u p.1)[p.2.1 * n p.1 + p.2.2]?.getD (0,0,0), ?_, ?_⟩
  · have hrow : Computable (fun p : A × ℕ × ℕ => p.2.1) :=
      Computable.fst.comp Computable.snd
    have hcol : Computable (fun p : A × ℕ × ℕ => p.2.2) :=
      Computable.snd.comp Computable.snd
    exact (Computable.list_getElem?.comp (hu.comp Computable.fst)
      (Primrec.nat_add.to_comp.comp
        (Primrec.nat_mul.to_comp.comp hrow (hn.comp Computable.fst)) hcol)).option_getD
        (Computable.const (0,0,0))
  · intro a r s
    rfl

private theorem lift_computable {A : Type} [Primcodable A] {i : A → Input}
    (hi : Computable i) {k : A → ℕ} (hk : Computable k) (link : Fin 4) :
    MatrixComputable (fun a => (i a).channel.lift (k a) ((i a).matrix link)) := by
  let code : A × ℕ × ℕ → QCode := fun p =>
    let d := (i p.1).1
    let m := k p.1
    if p.2.1 % m = p.2.2 % m then
      (i p.1).2[link.val * (d*d) + (p.2.1 / m) * d + p.2.2 / m]?.getD (0,0,0)
    else (0,0,0)
  refine ⟨code, ?_, ?_⟩
  · have hd : Computable (fun p : A × ℕ × ℕ => (i p.1).1) :=
      Computable.fst.comp (hi.comp Computable.fst)
    have hl : Computable (fun p : A × ℕ × ℕ => (i p.1).2) :=
      Computable.snd.comp (hi.comp Computable.fst)
    have hm : Computable (fun p : A × ℕ × ℕ => k p.1) := hk.comp Computable.fst
    have hr : Computable (fun p : A × ℕ × ℕ => p.2.1) := Computable.fst.comp Computable.snd
    have hs : Computable (fun p : A × ℕ × ℕ => p.2.2) := Computable.snd.comp Computable.snd
    have hsame : Computable (fun p : A × ℕ × ℕ => decide (p.2.1 % k p.1 = p.2.2 % k p.1)) :=
      Primrec.eq.decide.to_comp.comp
        (Primrec.nat_mod.to_comp.comp hr hm) (Primrec.nat_mod.to_comp.comp hs hm)
    have hindex : Computable (fun p : A × ℕ × ℕ =>
        link.val * ((i p.1).1 * (i p.1).1) + (p.2.1 / k p.1) * (i p.1).1 + p.2.2 / k p.1) :=
      Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.const link.val)
          (Primrec.nat_mul.to_comp.comp hd hd))
        (Primrec.nat_mul.to_comp.comp (Primrec.nat_div.to_comp.comp hr hm) hd))
        (Primrec.nat_div.to_comp.comp hs hm)
    exact (hsame.cond ((Computable.list_getElem?.comp hl hindex).option_getD
      (Computable.const (0,0,0))) (Computable.const (0,0,0))).of_eq fun p => by
        simp [code]
  · intro a r s
    change Fin ((i a).1 * k a) at r s
    change ((code (a,r.val,s.val)).val : ℝ) =
      if (finProdFinEquiv.symm r).2 = (finProdFinEquiv.symm s).2 then
        ((i a).matrix link (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm s).1 : ℝ)
      else 0
    have heq : r.val % k a = s.val % k a ↔
        (finProdFinEquiv.symm r).2 = (finProdFinEquiv.symm s).2 :=
      (Fin.ext_iff (a := (finProdFinEquiv.symm r).2)
        (b := (finProdFinEquiv.symm s).2)).symm
    by_cases h : (finProdFinEquiv.symm r).2 = (finProdFinEquiv.symm s).2
    · simp only [code, ite_eq_left (heq.mpr h), ite_eq_left h, Input.matrix, Matrix.of_apply,
        Input.entryIndex_val]
      rfl
    · simp [code, mt heq.mp h, show r.modNat ≠ s.modNat from h, QCode.val]

private theorem gram_posSemidef {n : ℕ} (X : Mat n) : (gram X).PosSemidef := by
  simpa [gram] using Matrix.posSemidef_self_mul_conjTranspose X

/-- The factor-pair test uses two trace bounds and an exact rational inequality. -/
theorem beats_computable :
    ∃ f : Input × ℕ × QCode × List QCode × List QCode → Bool,
      Computable f ∧ ∀ i k q u v, (f (i,k,q,u,v) = true ↔ beats i k q u v) := by
  let W := Input × ℕ × QCode × List QCode × List QCode
  let i : W → Input := Prod.fst
  let k : W → ℕ := fun w => w.2.1
  let n : W → ℕ := fun w => (i w).channel.d * k w
  let q : W → QCode := fun w => w.2.2.1
  let u : W → List QCode := fun w => w.2.2.2.1
  let v : W → List QCode := fun w => w.2.2.2.2
  have hi : Computable i := Computable.fst
  have hk : Computable k := Computable.fst.comp Computable.snd
  have hn : Computable n := Primrec.nat_mul.to_comp.comp (Computable.fst.comp hi) hk
  have hq : Computable q := Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hu : Computable u := Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hv : Computable v := Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  let S : ∀ w, Mat (n w) := fun w => gram (factor (n w) (u w))
  let T : ∀ w, Mat (n w) := fun w => gram (factor (n w) (v w))
  have hS : MatrixComputable S :=
    (factor_computable hn hu).mul (factor_computable hn hu).transpose hn
  have hT : MatrixComputable T :=
    (factor_computable hn hv).mul (factor_computable hn hv).transpose hn
  have htransfer (link : Fin 4) {M : ∀ w, Mat (n w)} (hM : MatrixComputable M) :
      MatrixComputable (fun w => (i w).channel.transfer (k w) ((i w).matrix link) (M w)) :=
    let hL := lift_computable hi hk link
    (hL.mul hM hn).mul hL.transpose hn
  let A : ∀ w, Mat (n w) := fun w => (i w).channel.transfer (k w) (i w).channel.h11 (S w)
  let B : ∀ w, Mat (n w) := fun w => (i w).channel.transfer (k w) (i w).channel.h12 (T w)
  let C : ∀ w, Mat (n w) := fun w => (i w).channel.transfer (k w) (i w).channel.h21 (S w)
  let D : ∀ w, Mat (n w) := fun w => (i w).channel.transfer (k w) (i w).channel.h22 (T w)
  have hA : MatrixComputable A := htransfer 0 hS
  have hB : MatrixComputable B := htransfer 1 hT
  have hC : MatrixComputable C := htransfer 2 hS
  have hD : MatrixComputable D := htransfer 3 hT
  have hI := MatrixComputable.one n
  obtain ⟨ts, hts, ts_spec⟩ := hS.trace hn
  obtain ⟨tt, htt, tt_spec⟩ := hT.trace hn
  obtain ⟨ab, hab, ab_spec⟩ := ((hI.add hA).add hB).det hn
  obtain ⟨cd, hcd, cd_spec⟩ := ((hI.add hC).add hD).det hn
  obtain ⟨b, hb, b_spec⟩ := (hI.add hB).det hn
  obtain ⟨c, hc, c_spec⟩ := (hI.add hC).det hn
  let budget : W → QCode := fun w => (n w,0,1)
  have hbudget : Computable budget := hn.pair (Computable.const (0,1))
  have budget_spec (w : W) : ((budget w).val : ℝ) = ((i w).channel.d : ℝ) * (k w) / 2 := by
    simp [budget, QCode.val, n]
    norm_num
  let okS : W → Bool := fun w => !(decide ((budget w).val < (ts w).val))
  let okT : W → Bool := fun w => !(decide ((budget w).val < (tt w).val))
  have hokS : Computable okS := Primrec.not.to_comp.comp (QCode.lt_comp.comp hbudget hts)
  have hokT : Computable okT := Primrec.not.to_comp.comp (QCode.lt_comp.comp hbudget htt)
  let better : W → Bool := fun w =>
    decide ((QCode.mul (q w) (QCode.mul (b w) (c w))).val < (QCode.mul (ab w) (cd w)).val)
  have hbetter : Computable better := QCode.lt_comp.comp
    (QCode.mul_comp.comp hq (QCode.mul_comp.comp hb hc)) (QCode.mul_comp.comp hab hcd)
  have okS_spec (w : W) : okS w = true ↔ admissible (i w) (k w) (u w) := by
    change okS w = true ↔ (S w).trace ≤ _
    simp only [okS, Bool.not_eq_true', decide_eq_false_iff_not, not_lt, ← Rat.cast_le (K := ℝ),
      ts_spec, budget_spec]
  have okT_spec (w : W) : okT w = true ↔ admissible (i w) (k w) (v w) := by
    change okT w = true ↔ (T w).trace ≤ _
    simp only [okT, Bool.not_eq_true', decide_eq_false_iff_not, not_lt, ← Rat.cast_le (K := ℝ),
      tt_spec, budget_spec]
  have better_spec (w : W) :
      better w = true ↔ ((q w).val : ℝ) < (i w).channel.detRatio (k w) (S w) (T w) := by
    obtain ⟨hpB, hpC⟩ := (i w).channel.interference_det_pos
      (gram_posSemidef (factor (n w) (u w))) (gram_posSemidef (factor (n w) (v w)))
    change 0 < (1 + B w).det at hpB
    change 0 < (1 + C w).det at hpC
    change better w = true ↔ ((q w).val : ℝ) <
      ((1 + A w + B w).det * (1 + C w + D w).det) / ((1 + B w).det * (1 + C w).det)
    rw [lt_div_iff₀ (mul_pos hpB hpC)]
    simp only [better, decide_eq_true_eq, QCode.val_mul, ← Rat.cast_lt (K := ℝ), Rat.cast_mul,
      b_spec, c_spec, ab_spec, cd_spec]
  refine ⟨fun w => okS w && (okT w && better w),
    Primrec.and.to_comp.comp hokS (Primrec.and.to_comp.comp hokT hbetter), ?_⟩
  intro i' k' q' u' v'
  rw [Bool.and_eq_true, Bool.and_eq_true, okS_spec, okT_spec, better_spec]
  rfl

end Capacity.LengthGrid
