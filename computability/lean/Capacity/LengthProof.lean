import Capacity.CapSearch
import Capacity.LengthRound
import Capacity.LengthEnum
import Capacity.LengthPerturb
import Capacity.LengthObjective

/-! A finite rational search suffices at any fixed positive error. The algorithm
only compares rational numbers attached to individual covariance factors.
All real optimizations occur in the proof of its accuracy. -/

noncomputable section

namespace Capacity.LengthGrid
open Matrix
open scoped Matrix.Norms.L2Operator

private theorem listAny {A B : Type} [Primcodable A] [Primcodable B]
    {L : A → List B} {p : A → B → Bool} (z : B)
    (hL : Computable L) (hp : Computable₂ p) :
    Computable (fun a => (L a).any (p a)) := by
  let step (a : A) (s : ℕ × Bool) := s.2 || p a ((L a)[s.1]?.getD z)
  have hc : Computable₂ step := by
    refine Computable₂.mk (Primrec.or.to_comp.comp (Computable.snd.comp Computable.snd)
      (hp.comp Computable.fst ?_))
    exact (Computable.list_getElem?.comp (hL.comp Computable.fst)
      (Computable.fst.comp Computable.snd)).option_getD (Computable.const z)
  refine (Computable.nat_rec (Computable.list_length.comp hL)
    (Computable.const false) hc).of_eq fun a => ?_
  have spec (n : ℕ) :
      Nat.rec (motive := fun _ => Bool) false (fun i b => step a (i,b)) n = true ↔
      ∃ j < n, p a ((L a)[j]?.getD z) = true := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [step, Bool.or_eq_true] at ih ⊢
      rw [ih]
      constructor
      · rintro (⟨j, hj, hjp⟩ | h)
        · exact ⟨j, by omega, hjp⟩
        · exact ⟨n, by omega, h⟩
      · rintro ⟨j, hj, h⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | rfl
        · exact Or.inl ⟨j, hj', h⟩
        · exact Or.inr h
  apply Bool.eq_iff_iff.mpr
  rw [spec, List.any_eq_true]
  constructor
  · rintro ⟨j, hj, h⟩
    rw [List.getElem?_eq_getElem hj, Option.getD_some] at h
    exact ⟨_, List.getElem_mem hj, h⟩
  · rintro ⟨b, hb, h⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
    exact ⟨j, hj, by rw [List.getElem?_eq_getElem hj, Option.getD_some]; exact h⟩

private abbrev Candidates := ℕ → List (List QCode)

private def choices (L : Candidates) (i : Input) (k : ℕ) :=
  [] :: L (i.channel.d*k)

private def rate (i : Input) (k : ℕ) (u v : List QCode) :=
  i.channel.gaussianRate k (gram (factor (i.channel.d*k) u)) (gram (factor (i.channel.d*k) v))

private def rates (L : Candidates) (i : Input) (k : ℕ) : Set ℝ :=
  {r | ∃ u ∈ choices L i k, ∃ v ∈ choices L i k,
    admissible i k u ∧ admissible i k v ∧ r = rate i k u v}

private def best (L : Candidates) (i : Input) (k : ℕ) : ℝ := sSup (rates L i k)

private theorem gram_psd {n : ℕ} (X : Mat n) : (gram X).PosSemidef := by
  simpa [gram] using Matrix.posSemidef_self_mul_conjTranspose X

private theorem zero_mem (L : Candidates) (i : Input) (k : ℕ) : 0 ∈ rates L i k := by
  have hz (n : ℕ) : factor n [] = 0 := by
    ext x y
    simp [factor, QCode.val]
  have adm : admissible i k [] := by
    simp only [admissible, hz, gram, Matrix.zero_mul, Matrix.trace_zero]
    positivity
  have hmem : [] ∈ choices L i k := List.mem_cons_self
  exact ⟨[], hmem, [], hmem, adm, adm, by
    simp only [rate, hz, gram, Matrix.zero_mul]
    change (0 : ℝ) = i.channel.gaussianRate k 0 0
    generalize i.channel = H
    simp [Channel.gaussianRate, Channel.detRatio, Channel.transfer]⟩

private theorem greatest (L : Candidates) (i : Input) (k : ℕ) :
    IsGreatest (rates L i k) (best L i k) := by
  have finite : (rates L i k).Finite := by
    have h := (choices L i k).finite_toSet
    refine ((h.prod h).image (fun t => rate i k t.1 t.2)).subset ?_
    rintro r ⟨u, hu, v, hv, _, _, rfl⟩
    exact ⟨(u,v), ⟨hu,hv⟩, rfl⟩
  obtain ⟨r, hr, hmax⟩ := finite.isCompact.exists_isMaxOn ⟨0, zero_mem L i k⟩
    (continuousOn_id : ContinuousOn id (rates L i k))
  have hg : IsGreatest (rates L i k) r := ⟨hr, fun _ ha => hmax ha⟩
  rwa [best, hg.csSup_eq]

private theorem best_le (L : Candidates) (i : Input) (k : ℕ) :
    best L i k ≤ i.channel.gaussianK k := by
  obtain ⟨u, _, v, _, hu, hv, he⟩ := (greatest L i k).1
  exact i.channel.gaussianRate_le_gaussianK ⟨_, _, gram_psd _, gram_psd _, hu, hv, he⟩

private theorem best_iff (L : Candidates) (i : Input) {k : ℕ} (hd : 0 < i.channel.d)
    (hk : 0 < k) (q : QCode) :
    (∃ u ∈ choices L i k, ∃ v ∈ choices L i k, beats i k q u v) ↔
    (q.val : ℝ) < Real.exp (2 * (i.channel.d : ℝ) * k * best L i k) := by
  have he (u v : List QCode) :
      Real.exp (2 * (i.channel.d : ℝ) * k * rate i k u v) =
      i.channel.detRatio k (gram (factor (i.channel.d*k) u)) (gram (factor (i.channel.d*k) v)) :=
    i.channel.gaussianRate_exp hd hk (gram_psd _) (gram_psd _)
  constructor
  · rintro ⟨u, hu, v, hv, hau, hav, hq⟩
    rw [← he] at hq
    exact hq.trans_le (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      ((greatest L i k).2 ⟨u, hu, v, hv, hau, hav, rfl⟩)
      (i.channel.normalization_pos hd hk).le))
  · intro h
    obtain ⟨u, hu, v, hv, hau, hav, hbest⟩ := (greatest L i k).1
    rw [hbest, he] at h
    exact ⟨u, hu, v, hv, hau, hav, h⟩

private theorem test_computable {L : Candidates} (hL : Computable L) :
    ∃ f : Input × ℕ × QCode → Bool, Computable f ∧
      ∀ i k q, (f (i,k,q) = true ↔ ∃ u ∈ choices L i k,
        ∃ v ∈ choices L i k, beats i k q u v) := by
  obtain ⟨f, hf, hspec⟩ := beats_computable
  let test (a : Input × ℕ × QCode) (u v : List QCode) := f (a.1,a.2.1,a.2.2,u,v)
  let inputs (a : Input × ℕ × QCode) := choices L a.1 a.2.1
  have hc : Computable inputs :=
    Computable.list_cons.comp (Computable.const []) (hL.comp (Primrec.nat_mul.to_comp.comp
      (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd)))
  have ht : Computable₂ (fun p : (Input × ℕ × QCode) × List QCode => test p.1 p.2) := by
    let A := Input × ℕ × QCode
    have ha : Computable (fun t : (A × List QCode) × List QCode => t.1.1) :=
      Computable.fst.comp Computable.fst
    exact Computable₂.mk (hf.comp ((Computable.fst.comp ha).pair
      ((Computable.fst.comp (Computable.snd.comp ha)).pair
      ((Computable.snd.comp (Computable.snd.comp ha)).pair
      ((Computable.snd.comp Computable.fst).pair Computable.snd)))))
  refine ⟨fun a => (inputs a).any (fun u => (inputs a).any (test a u)),
    listAny [] hc (Computable₂.mk (listAny [] (hc.comp Computable.fst) ht)), ?_⟩
  intro i k q
  simp only [inputs, test, List.any_eq_true, hspec]

variable {alphabet : Finset ℚ} {w : ℕ} {fixed : ∀ d : ℕ, Fin d → ℚ} {c : ℚ}

private theorem grid_approximation {L : Candidates} (hL : Computable L)
    {δ : ℚ} (hδ : 0 < δ) :
    ∃ f : Input × ℕ →. QCode, Partrec f ∧
      ∀ i, Family alphabet w fixed c i → ∀ n, ∃ q ∈ f (i,n),
        |(q.val : ℝ) - HaltingGap.cappedRate (best L) i n| ≤ (δ : ℝ) := by
  let scale (t : Input × ℕ) : ℕ := 2 * t.1.1 * t.2
  have hscale : Computable scale := Primrec.to_comp
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.fst.comp Primrec.fst)) Primrec.snd)
  apply HaltingGap.capped_approximation_of_exp_comparator (Family alphabet w fixed c)
    (best L) scale hscale
    (fun i hi k hk => Nat.mul_pos (Nat.mul_pos (by decide) hi.dim_pos) hk)
    (fun i _ => (greatest L i 1).2 (zero_mem L i 1))
    (fun i hi k hk => (best_le L i k).trans (gaussianK_le_four_of_family hi hk)) hδ
  obtain ⟨test, ht, htest⟩ := test_computable hL
  refine ⟨_, ht.partrec, fun i hi k hk q => ⟨_, Part.mem_some _, ?_⟩⟩
  have hs : (scale (i,k) : ℝ) = 2 * (i.channel.d : ℝ) * k := by simp [scale]
  rw [hs]
  exact (htest i k q).trans (best_iff L i hi.dim_pos hk q)

private theorem capped_error {L : Candidates} {i : Input} {δ : ℝ}
    (h : ∀ k, 0 < k → i.channel.gaussianK k ≤ best L i k + δ) (n : ℕ) :
    let G (j : Input) (k : ℕ) := j.channel.gaussianK k
    |HaltingGap.cappedRate (best L) i n - HaltingGap.cappedRate G i n| ≤ δ := by
  intro G
  have comparison (m : ℕ) : HaltingGap.cappedRate (best L) i m ≤ HaltingGap.cappedRate G i m ∧
      HaltingGap.cappedRate G i m ≤ HaltingGap.cappedRate (best L) i m + δ := by
    induction m with
    | zero => exact ⟨best_le L i 1, h 1 one_pos⟩
    | succ m ih =>
      rw [HaltingGap.cappedRate, HaltingGap.cappedRate, ← max_add_add_right]
      exact ⟨max_le_max ih.1 (best_le L i _), max_le_max ih.2 (h _ (by omega))⟩
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (comparison n).1)]
  exact sub_le_iff_le_add'.mpr (comparison n).2

/-- For every dimension we can generate a finite list containing a close,
admissible rational approximation to every feasible covariance. -/
private theorem mesh {e : ℝ} (he : 0 < e) :
    ∃ L : Candidates, Computable L ∧ ∀ (i : Input) (k : ℕ) (S : Mat (i.channel.d*k)),
      S.PosSemidef → S.trace ≤ (i.channel.d : ℝ) * k / 2 →
      ∃ u ∈ choices L i k, admissible i k u ∧ ‖S - gram (factor (i.channel.d*k) u)‖ ≤ e := by
  obtain ⟨d, hd, hround⟩ := round_covariances he
  obtain ⟨f, hf, henum⟩ := enumerate_mesh
  refine ⟨fun n => f (n, d n), hf.comp (Computable.id.pair hd), ?_⟩
  intro i k S hp ht
  obtain ⟨X, hX, htrace, hnorm⟩ := hround (i.channel.d*k) S hp
    (by rw [Nat.cast_mul]; exact ht)
  obtain ⟨u, hu, heq⟩ := henum _ _ X hX
  refine ⟨u, List.mem_cons_of_mem _ hu, ?_, ?_⟩
  · rw [admissible, heq]
    rwa [Nat.cast_mul] at htrace
  · rwa [heq]

/-- At each fixed rational precision a finite Gaussian word cap is
partially computable on the promised family. -/
theorem approximation {δ : ℚ} (hδ : 0 < δ) :
    ∃ f : Input × ℕ →. QCode, Partrec f ∧
      ∀ i, Family alphabet w fixed c i → ∀ n, ∃ q ∈ f (i,n),
        |(q.val : ℝ) - HaltingGap.cappedRate (fun a k => a.channel.gaussianK k) i n| ≤ (δ : ℝ) := by
  let e := min (1 / 100 : ℝ) ((δ : ℝ) / 200)
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨L, hL, hmesh⟩ := mesh he
  obtain ⟨f, hf, hgrid⟩ := grid_approximation (alphabet := alphabet) (w := w)
    (fixed := fixed) (c := c) hL (show 0 < δ / 2 by positivity)
  refine ⟨f, hf, ?_⟩
  intro i hi n
  obtain ⟨q, hq, herr⟩ := hgrid i hi n
  refine ⟨q, hq, ?_⟩
  have h (k : ℕ) (hk : 0 < k) : i.channel.gaussianK k ≤ best L i k + 100 * e := by
    obtain ⟨S, T, hS, hT, tS, tT, hmax⟩ := i.channel.gaussianK_mem k
    obtain ⟨u, hu, hau, hnormu⟩ := hmesh i k S hS tS
    obtain ⟨v, hv, hav, hnormv⟩ := hmesh i k T hT tT
    have huvr : rate i k u v ≤ best L i k := (greatest L i k).2
      ⟨u, hu, v, hv, hau, hav, rfl⟩
    rw [hmax]
    exact (rate_perturbation hi hk he (min_le_left _ _) hS hT (gram_psd _) (gram_psd _)
      hnormu hnormv).trans (add_le_add_left huvr _)
  have hcap := capped_error h n
  refine (abs_sub_le _ (HaltingGap.cappedRate (best L) i n) _).trans
    ((add_le_add herr hcap).trans ?_)
  push_cast
  linarith only [show e ≤ (δ : ℝ) / 200 from min_le_right _ _]

end Capacity.LengthGrid

namespace Capacity

/-- A computable length bound would give a fixed-error approximation of
Gaussian capacity by the finite rational search. -/
theorem no_length_bound_of_family {alphabet : Finset ℚ} {w : ℕ}
    {fixed : ∀ d : ℕ, Fin d → ℚ} {c : ℚ}
    {x : Nat.Partrec.Code → Input} {r : Nat.Partrec.Code → QCode} {η : ℚ}
    (h : HaltingGap (fun i : Input => i.channel.gaussian) (Family alphabet w fixed c) x r η) :
    ¬ HaltingGap.HasLengthBound (Family alphabet w fixed c)
      (fun i => i.channel.gaussian) (fun i k => i.channel.gaussianK k) (η / 2) := by
  exact h.no_length_bound_of_approximation (fun i _ k hk => i.channel.gaussianK_le_gaussian hk)
    (LengthGrid.approximation (div_pos h.pos (by norm_num)))

end Capacity
