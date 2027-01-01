import Networks.ICSumTableBoxesCertificate
import Networks.ICSumUniformBase

/-! One finite test algorithm for all scalar interference channels. Each
query specifies the code, the clipping and numerical precision indices,
and the rational error threshold. The channel is an additional input. -/

noncomputable section
namespace Networks.ICSum

open Letters Letters.Channel Letters.Operational MeasureTheory Capacity Filter
open scoped Topology

private theorem accept_three {β : Type} [Primcodable β] (e : β → Bool) (x q : β → QCode)
    (he : Computable e) (hx : Computable x) (hq : Computable q) :
    Computable (fun z => cond (e z)
      (cond (decide (QCode.val (0,0,0) < (q z).val))
        (cond (decide ((q z).val < QCode.val (1,0,1)))
          (decide ((x z).val < (q z).val)) false)
        false) false) :=
  Computable.cond he
    (Computable.cond (QCode.lt_comp.comp (Computable.const (0,0,0)) hq)
      (Computable.cond (QCode.lt_comp.comp hq (Computable.const (1,0,1)))
        (QCode.lt_comp.comp hx hq) (Computable.const false))
      (Computable.const false))
    (Computable.const false)

private theorem accept_uniform {γ α : Type} [Primcodable γ] [Primcodable α]
    (bound : γ → α → ℕ → ℕ → QCode) (energy : γ → α → Bool)
    (hb : Computable (fun z : γ × α × ℕ × ℕ => bound z.1 z.2.1 z.2.2.1 z.2.2.2))
    (he : Computable (fun z : γ × α => energy z.1 z.2)) :
    Computable (fun z : γ × TableQuery α => TableQuery.accept (energy z.1) (bound z.1) z.2) := by
  have ha : Computable (fun z : γ × TableQuery α => z.2.1.1) :=
    Computable.fst.comp (Computable.fst.comp Computable.snd)
  have hc : Computable (fun z : γ × TableQuery α => z.2.2) :=
    Computable.snd.comp Computable.snd
  have hd : Computable (fun z : γ × TableQuery α =>
      bound z.1 z.2.1.1 z.2.1.2.1 z.2.1.2.2) :=
    hb.comp (Computable.fst.pair (Computable.fst.comp Computable.snd))
  exact (accept_three _ _ _ (he.comp (Computable.fst.pair ha)) hd hc).of_eq (fun _ => rfl)

/-- Uniform finite tests for arbitrary user counts and rational gain matrices.
Each fixed channel uses the same soundness and density arguments as in
`tableCertificate`. -/
theorem effectiveFamily_of_tables {α : Type} [Primcodable α] (n : α → ℕ)
    (u : ∀ p : Input, ∀ a, Fin p.1 → User (n a+1))
    (bound : Input → α → ℕ → ℕ → QCode) (energy : Input → α → Bool)
    (hn : Computable n)
    (hm : Computable fun z : Input × α => ∏ i, Fintype.card (u z.1 z.2 i).M)
    (hb : Computable (fun z : Input × α × ℕ × ℕ => bound z.1 z.2.1 z.2.2.1 z.2.2.2))
    (he : Computable (fun z : Input × α => energy z.1 z.2))
    (heq : ∀ (p : Input) a, energy p a = true ↔ ∀ i,
      (∫ m, ‖(u p a i).X m‖ ^ 2 ∂Fano.uniform (u p a i).M) < (n a+1 : ℕ))
    (hs : ∀ (p : Input) a t k, (channel p).jointError (u p a) ≤ ((bound p a t k).val : ℝ))
    (hlim : ∀ (p : Input) a, ∃ f : ℕ → ℝ,
      (∀ t, Tendsto (fun k => ((bound p a t k).val : ℝ)) atTop (𝓝 (f t))) ∧
        Tendsto f atTop (𝓝 (∑ i, (1 - success (channel p) (u p a) i))))
    (hrep : ∀ (p : Input) (d : ℕ) (v : Fin p.1 → User (d+1)), (∀ i, IsTable (v i)) →
      ∃ a : α, n a = d ∧ (∏ i, Fintype.card (u p a i).M) = (∏ i, Fintype.card (v i).M) ∧
        (channel p).jointError (u p a) = (channel p).jointError v ∧
        (∀ i, (∫ m, ‖(u p a i).X m‖ ^ 2 ∂Fano.uniform (u p a i).M) =
          (∫ m, ‖(v i).X m‖ ^ 2 ∂Fano.uniform (v i).M))) :
    EffectiveFamily := by
  have cm (p : Input) : Computable (fun a : α => ∏ i, Fintype.card (u p a i).M) :=
    hm.comp ((Computable.const p).pair Computable.id)
  have cb (p : Input) : Computable (fun x : α × ℕ × ℕ => bound p x.1 x.2.1 x.2.2) :=
    hb.comp ((Computable.const p).pair Computable.id)
  have ce (p : Input) : Computable (energy p) :=
    he.comp ((Computable.const p).pair Computable.id)
  let book (p : Input) : Certificate (channel p) (TableQuery α) :=
    tableCertificate (channel p) n (u p) (bound p) (energy p) hn
      (cm p) (cb p) (ce p) (heq p) (hs p) (hlim p) (hrep p)
  have ha : Computable (fun z : Input × TableQuery α => z.2.1.1) :=
    Computable.fst.comp (Computable.fst.comp Computable.snd)
  refine ⟨TableQuery α, inferInstance, ⟨{
    book := book
    valid_comp := ?_
    m_comp := ?_
    n_comp := ?_
    t_comp := ?_
  }⟩⟩
  · exact (accept_uniform bound energy hb he).of_eq (fun _ => rfl)
  · exact (hm.comp (Computable.fst.pair ha)).of_eq (fun _ => rfl)
  · exact (hn.comp ha).of_eq (fun _ => rfl)
  · have hc : Computable (fun z : Input × TableQuery α => z.2.2) :=
      Computable.snd.comp Computable.snd
    exact hc.of_eq (fun _ => rfl)

end Networks.ICSum
