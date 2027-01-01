import Networks.RangeLog
import Networks.RangeContacts
import Networks.RangeRec

/-! Uniform search for dyadic contacts satisfying the strict contact tests. -/

noncomputable section

namespace Networks.Range

open scoped Computability

/-- A computable contact family supplies all four natural-number coordinates. -/
structure CContact {α : Type} [Primcodable α] (c : α → Contact) : Prop where
  m : Computable (fun i => (c i).m)
  n : Computable (fun i => (c i).n)
  k : Computable (fun i => (c i).k)
  l : Computable (fun i => (c i).l)

namespace CContact

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem const (c : Contact) : CContact (fun _ : α => c) :=
  ⟨Computable.const _, Computable.const _, Computable.const _, Computable.const _⟩

theorem comp {c : β → Contact} {f : α → β} (hc : CContact c) (hf : Computable f) :
    CContact (fun i => c (f i)) :=
  ⟨hc.m.comp hf, hc.n.comp hf, hc.k.comp hf, hc.l.comp hf⟩

theorem b {c : α → Contact} (hc : CContact c) : QR (fun i => (c i).b) := by
  simpa [Contact.b] using (QR.natCast hc.m).div ((QR.const (2 : ℚ)).natPow hc.n)

theorem d {c : α → Contact} (hc : CContact c) : QR (fun i => (c i).d) := by
  simpa [Contact.d] using (QR.natCast hc.k).div ((QR.const (2 : ℚ)).natPow hc.l)

private theorem leftSNR {c : α → Contact} {w : α → ℝ} (hc : CContact c) (hW : QR w) :
    QR (fun i => (c i).b ^ 2 / w i) :=
  (hc.b.pow 2).div hW

private theorem rightSNR {c : α → Contact} (r : ℚ) {w : α → ℝ}
    (hc : CContact c) (hW : QR w) : QR (fun i => r * (c i).d ^ 2 / (1 - w i)) := by
  simpa using ((QR.const r).mul (hc.d.pow 2)).div ((QR.const 1).sub hW)

omit [Primcodable α] in
private theorem leftSNR_nonneg (c : α → Contact) {w : α → ℝ}
    (hw : ∀ i, 0 < w i ∧ w i < 1) (i : α) : 0 ≤ (c i).b ^ 2 / w i :=
  div_nonneg (sq_nonneg _) (hw i).1.le

omit [Primcodable α] in
private theorem rightSNR_nonneg (c : α → Contact) {r : ℚ} (hr : 0 < r) {w : α → ℝ}
    (hw : ∀ i, 0 < w i ∧ w i < 1) (i : α) : 0 ≤ r * (c i).d ^ 2 / (1 - w i) :=
  div_nonneg (mul_nonneg (by exact_mod_cast hr.le) (sq_nonneg _)) (sub_nonneg.mpr (hw i).2.le)

private theorem log_one_add {f : α → ℝ} (hf : QR f) (hn : ∀ i, 0 ≤ f i) :
    Effective (fun i => Real.log (1 + f i)) := by
  have h : QR (fun i => 1 + f i) := by simpa using (QR.const 1).add hf
  exact h.log fun i => add_pos_of_pos_of_nonneg zero_lt_one (hn i)

private theorem phi_effective {f : α → ℝ} (hf : QR f) (hn : ∀ i, 0 ≤ f i) :
    Effective (fun i => Networks.phi (f i)) := by
  have h : QR (fun i => 1 + f i) := by simpa using (QR.const 1).add hf
  simpa only [Networks.phi] using (log_one_add hf hn).sub (Effective.ofQR (hf.div h))

private theorem half {f : α → ℝ} (hf : Effective f) :
    Effective (fun i => f i / 2) := by
  have hh : QR (fun _ : α => (2 : ℝ)⁻¹) := by simpa using (QR.const ((2 : ℚ)⁻¹))
  exact (hf.mulQR hh).congr fun i => by rw [div_eq_mul_inv, mul_comm]

/-- The rate has a uniform effective name when the rank is rational. -/
theorem rate {c : α → Contact} {r : ℚ} {w : α → ℝ} (hc : CContact c) (hr : 0 < r)
    (hW : QR w) (hw : ∀ i, 0 < w i ∧ w i < 1) :
    Effective (fun i => (c i).rate r (w i)) := by
  have hW' : QR (fun i => 1 - w i) := by simpa using (QR.const 1).sub hW
  have hL := log_one_add (hc.leftSNR hW) (leftSNR_nonneg c hw)
  have hR := log_one_add (hc.rightSNR r hW) (rightSNR_nonneg c hr hw)
  simpa only [Contact.rate, fixedRate, nominalRate] using half ((hL.mulQR hW).add (hR.mulQR hW'))

/-- The price has a uniform effective name at the same rank. -/
theorem price {c : α → Contact} {r : ℚ} {w : α → ℝ} (hc : CContact c) (hr : 0 < r)
    (hW : QR w) (hw : ∀ i, 0 < w i ∧ w i < 1) :
    Effective (fun i => (c i).price r (w i)) := by
  have hL := phi_effective (hc.leftSNR hW) (leftSNR_nonneg c hw)
  have hR := phi_effective (hc.rightSNR r hW) (rightSNR_nonneg c hr hw)
  exact hL.sub hR

/-- All six strict tests can be semidecided on a computable family of candidates. -/
theorem good_re {c : α → Contact} {r T : ℚ} (ρ : ℚ) {w s ε : α → ℝ}
    (hc : CContact c) (hr : 0 < r) (hT : 0 < T) (hW : QR w) (hs : QR s) (hε : QR ε)
    (hw : ∀ i, 0 < w i ∧ w i < 1) : REPred (fun i => (c i).Good r T ρ (w i) (s i) (ε i)) := by
  have hzero : Effective (fun _ : α => (0 : ℝ)) := by
    simpa using Effective.ofQR (QR.const (0 : ℚ))
  have hT' : ∀ _i : α, (0 : ℝ) ≤ T := fun _ => by exact_mod_cast hT.le
  have hnom : Effective (fun _ : α => Real.log (1 + (T : ℝ)) / 2) :=
    half (log_one_add (QR.const T) hT')
  have hP := (Effective.ofQR ((hc.leftSNR hW).sub (QR.const T))).abs_lt
    (Effective.ofQR (QR.const ρ))
  have hQ := (Effective.ofQR ((hc.rightSNR r hW).sub (QR.const T))).abs_lt
    (Effective.ofQR (QR.const ρ))
  have hRate := ((hc.rate hr hW hw).sub hnom).abs_lt (Effective.ofQR hε)
  have hPrice := ((hc.price hr hW hw).sub (Effective.ofQR hs)).abs_lt (Effective.ofQR hε)
  have hb := hzero.lt (Effective.ofQR hc.b)
  have hd := hzero.lt (Effective.ofQR hc.d)
  simpa only [Contact.Good] using re_and hb (re_and hd (re_and hP (re_and hQ (re_and hRate hPrice))))

end CContact

private abbrev ContactCode := ℕ × ℕ × ℕ × ℕ

private def decodeContact (t : ContactCode) : Contact :=
  ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩

private theorem decodeContact_comp : CContact decodeContact :=
  ⟨Computable.fst, Computable.fst.comp Computable.snd,
    Computable.fst.comp (Computable.snd.comp Computable.snd),
    Computable.snd.comp (Computable.snd.comp Computable.snd)⟩

/-- When a good contact exists at every input, dovetailed search gives one computable family. -/
theorem Contact.uniform_search {α : Type} [Primcodable α] {r T : ℚ} (ρ : ℚ)
    {w s ε : α → ℝ} (hr : 0 < r) (hT : 0 < T) (hW : QR w) (hs : QR s) (hε : QR ε)
    (hw : ∀ i, 0 < w i ∧ w i < 1)
    (hex : ∀ i, ∃ c : Contact, c.Good r T ρ (w i) (s i) (ε i)) :
    ∃ c : α → Contact, CContact c ∧ ∀ i, (c i).Good r T ρ (w i) (s i) (ε i) := by
  let R (i : α) (t : ContactCode) : Prop := (decodeContact t).Good r T ρ (w i) (s i) (ε i)
  have hRe : REPred (fun p : α × ContactCode => R p.1 p.2) :=
    (decodeContact_comp.comp Computable.snd).good_re ρ hr hT
      (hW.comp Computable.fst) (hs.comp Computable.fst) (hε.comp Computable.fst) (fun p => hw p.1)
  have hTotal (i : α) : ∃ t, R i t := by
    obtain ⟨⟨m, n, k, l⟩, h⟩ := hex i
    exact ⟨(m, n, k, l), h⟩
  obtain ⟨f, hf, hgood⟩ := re_choice (R := R) hRe hTotal
  exact ⟨fun i => decodeContact (f i), decodeContact_comp.comp hf, hgood⟩

end Networks.Range

#print axioms Networks.Range.CContact.rate
#print axioms Networks.Range.Contact.uniform_search
