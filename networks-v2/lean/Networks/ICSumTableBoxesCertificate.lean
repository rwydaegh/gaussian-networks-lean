import Networks.ICSumTableLaw
import Networks.ICSumCertificate

/-! Any computable family of table descriptions with two converging stages
of error bounds gives a single computable collection of finite tests.
The two stage indices are independent. No computable convergence rate is
needed for either stage. -/

noncomputable section
namespace Networks.ICSum

open Letters Letters.Channel Letters.Operational MeasureTheory Capacity Filter
open scoped Topology

variable {α : Type} [Primcodable α]

abbrev TableQuery (α : Type) := (α × ℕ × ℕ) × QCode

def TableQuery.accept (energy : α → Bool) (bound : α → ℕ → ℕ → QCode)
    (p : TableQuery α) : Bool :=
  cond (energy p.1.1)
    (cond (decide (QCode.val (0,0,0) < p.2.val))
      (cond (decide (p.2.val < QCode.val (1,0,1)))
        (decide ((bound p.1.1 p.1.2.1 p.1.2.2).val < p.2.val)) false)
      false)
    false

theorem TableQuery.accept_comp {energy : α → Bool} {bound : α → ℕ → ℕ → QCode}
    (he : Computable energy)
    (hb : Computable (fun p : α × ℕ × ℕ => bound p.1 p.2.1 p.2.2)) :
    Computable (TableQuery.accept energy bound) :=
  Computable.cond (he.comp (Computable.fst.comp Computable.fst))
    (Computable.cond (QCode.lt_comp.comp (Computable.const (0,0,0)) Computable.snd)
      (Computable.cond (QCode.lt_comp.comp Computable.snd (Computable.const (1,0,1)))
        (QCode.lt_comp.comp (hb.comp Computable.fst) Computable.snd) (Computable.const false))
      (Computable.const false))
    (Computable.const false)

omit [Primcodable α] in
private theorem checkTable_iff (energy : α → Bool) (bound : α → ℕ → ℕ → QCode)
    (a : α) (t k : ℕ) (q : QCode) :
    TableQuery.accept energy bound ((a,t,k),q) = true ↔ energy a = true ∧
      0 < (q.val : ℝ) ∧ (q.val : ℝ) < 1 / 2 ∧ ((bound a t k).val : ℝ) < (q.val : ℝ) := by
  have hz : QCode.val (0,0,0) = 0 := by norm_num [QCode.val]
  have hh : QCode.val (1,0,1) = 1 / 2 := by norm_num [QCode.val]
  have hc : ∀ b c : Bool, cond b c false = true ↔ b = true ∧ c = true := by decide
  simp only [TableQuery.accept, hc, decide_eq_true_eq, hz, hh]
  rw [← show (((1 / 2 : ℚ) : ℝ)) = 1 / 2 by norm_num]
  norm_cast

/-- Submitting both stage indices and a rational threshold makes every
candidate decidable. Every strict comparison at the limiting value is
eventually witnessed by some pair of indices. -/
def tableCertificate {ι : Type} [Fintype ι] (H : ScalarIC ι)
    {α : Type} [Primcodable α] (n : α → ℕ) (u : ∀ a, ι → User (n a+1))
    (bound : α → ℕ → ℕ → QCode) (energy : α → Bool)
    (hn : Computable n) (hm : Computable fun a => ∏ i, Fintype.card (u a i).M)
    (hb : Computable (fun p : α × ℕ × ℕ => bound p.1 p.2.1 p.2.2)) (he : Computable energy)
    (heq : ∀ a, energy a = true ↔ ∀ i,
      (∫ m, ‖(u a i).X m‖ ^ 2 ∂Fano.uniform (u a i).M) < (n a+1 : ℕ))
    (hs : ∀ a t k, H.jointError (u a) ≤ ((bound a t k).val : ℝ))
    (hlim : ∀ a, ∃ f : ℕ → ℝ, (∀ t, Tendsto (fun k => ((bound a t k).val : ℝ))
      atTop (𝓝 (f t))) ∧ Tendsto f atTop (𝓝 (∑ i, (1 - success H (u a) i))))
    (hrep : ∀ (d : ℕ) (v : ι → User (d+1)), (∀ i, IsTable (v i)) →
      ∃ a : α, n a = d ∧ (∏ i, Fintype.card (u a i).M) = (∏ i, Fintype.card (v i).M) ∧
        H.jointError (u a) = H.jointError v ∧
        (∀ i, (∫ m, ‖(u a i).X m‖ ^ 2 ∂Fano.uniform (u a i).M) =
          (∫ m, ‖(v i).X m‖ ^ 2 ∂Fano.uniform (v i).M))) :
    Certificate H (TableQuery α) := by
  refine {
    valid := TableQuery.accept energy bound
    m := fun p => ∏ i, Fintype.card (u p.1.1 i).M
    n := fun p => n p.1.1
    t := Prod.snd
    valid_comp := TableQuery.accept_comp he hb
    m_comp := hm.comp (Computable.fst.comp Computable.fst)
    n_comp := hn.comp (Computable.fst.comp Computable.fst)
    t_comp := Computable.snd
    sound := ?_
    dense := ?_
  }
  · rintro ⟨⟨a,t,k⟩,q⟩ hp
    obtain ⟨ha,hq,hq',hk⟩ := (checkTable_iff energy bound a t k q).mp hp
    exact ⟨n a + 1, u a, rfl, rfl, hq, hq', (hs a t k).trans_lt hk, (heq a).mp ha⟩
  · intro d hd v hv hp T hpT hT herr
    cases d with
    | zero => omega
    | succ d =>
      obtain ⟨a,ha,hm',hj,hen⟩ := hrep d v hv
      have ha' : energy a = true := by
        refine (heq a).mpr fun i => ?_
        rw [hen i, ha]
        exact hp i
      have hsum : (∑ i, (1 - success H (u a) i)) < T := by
        apply (failure_bounds H (u a)).2.trans_lt
        rwa [hj]
      obtain ⟨r, hr, hrT⟩ := exists_rat_btwn (max_lt hpT hsum)
      obtain ⟨q, rfl⟩ := QCode.surjective_val r
      obtain ⟨hq0, hq⟩ := max_lt_iff.mp hr
      obtain ⟨f, hk, ht⟩ := hlim a
      obtain ⟨t, hft⟩ := (ht.eventually (gt_mem_nhds hq)).exists
      obtain ⟨k, hbk⟩ := ((hk t).eventually (gt_mem_nhds hft)).exists
      exact ⟨((a,t,k),q), (checkTable_iff _ _ _ _ _ _).mpr
        ⟨ha', hq0, hrT.trans hT, hbk⟩, hm', congrArg Nat.succ ha, hrT.le⟩

/-- A fixed channel inherits the computable finite tests. -/
theorem effective_of_tables {ι : Type} [Fintype ι] (H : ScalarIC ι)
    {α : Type} [Primcodable α] (n : α → ℕ) (u : ∀ a, ι → User (n a+1))
    (bound : α → ℕ → ℕ → QCode) (energy : α → Bool)
    (hn : Computable n) (hm : Computable fun a => ∏ i, Fintype.card (u a i).M)
    (hb : Computable (fun p : α × ℕ × ℕ => bound p.1 p.2.1 p.2.2)) (he : Computable energy)
    (heq : ∀ a, energy a = true ↔ ∀ i,
      (∫ m, ‖(u a i).X m‖ ^ 2 ∂Fano.uniform (u a i).M) < (n a+1 : ℕ))
    (hs : ∀ a t k, H.jointError (u a) ≤ ((bound a t k).val : ℝ))
    (hlim : ∀ a, ∃ f : ℕ → ℝ, (∀ t, Tendsto (fun k => ((bound a t k).val : ℝ))
      atTop (𝓝 (f t))) ∧ Tendsto f atTop (𝓝 (∑ i, (1 - success H (u a) i))))
    (hrep : ∀ (d : ℕ) (v : ι → User (d+1)), (∀ i, IsTable (v i)) →
      ∃ a : α, n a = d ∧ (∏ i, Fintype.card (u a i).M) = (∏ i, Fintype.card (v i).M) ∧
        H.jointError (u a) = H.jointError v ∧
        (∀ i, (∫ m, ‖(u a i).X m‖ ^ 2 ∂Fano.uniform (u a i).M) =
          (∫ m, ‖(v i).X m‖ ^ 2 ∂Fano.uniform (v i).M))) :
    Effective H :=
  ⟨TableQuery α, inferInstance,
    ⟨tableCertificate H n u bound energy hn hm hb he heq hs hlim hrep⟩⟩

end Networks.ICSum
