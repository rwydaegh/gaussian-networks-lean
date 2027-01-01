import Networks.ExactBroadcastAPI

/-!
The common digital alphabet can be chosen at a fixed exponential rate.
It accommodates every packet, including the independent branch, under
the strict inequalities of the local coding interface.
-/
noncomputable section

namespace Networks.Exact

open Parity.Digital (label)

private theorem bits_le {n b w : ℕ} (hn : 0 < n) {R : ℝ}
    (h : payloadRate n b ≤ R) (hw : R ≤ w * Real.log (2 : ℝ)) :
    b ≤ w * n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have he := (div_le_iff₀ hn').mp (h.trans hw)
  have h' : (b : ℝ) ≤ (w : ℝ) * n := by
    apply (mul_le_mul_iff_left₀ hlog).mp
    linarith only [he]
  exact_mod_cast h'

/-- The order of quantifiers fixes the width before choosing any rate
backoff, error target, block length, or core alphabet. -/
theorem exists_broadcast_width (k : ℕ) (a d J Q w B : ℝ) :
    ∃ width : ℕ, ∀ {n b : ℕ} {L : PacketLengths k} {r : Fin k → ℝ},
      PacketFits L n a d r J Q w → payloadRate n b ≤ B →
      Nonempty (BroadcastLabels L b (2 ^ (width * n))) := by
  let R := max (max a d) (max (max J Q) (max w B))
  have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  obtain ⟨x, hx⟩ := exists_nat_gt (R / Real.log 2)
  have hx' := ((div_lt_iff₀ hlog).mp hx).le
  let width := (2 * (k*k) + 3) * x
  refine ⟨width, ?_⟩
  intro n b L r h hb
  have hrate {t : ℕ} (ht : payloadRate n t ≤ R) : t ≤ x * n :=
    bits_le h.block_pos ht hx'
  have ha := hrate (h.a_lt.le.trans ((le_max_left a d).trans (le_max_left _ _)))
  have hd := hrate (h.d_lt.le.trans ((le_max_right a d).trans (le_max_left _ _)))
  have hj := hrate (h.private_lt.le.trans
    ((le_max_left J Q).trans ((le_max_left _ _).trans (le_max_right _ _))))
  have hq := hrate (h.fresh_lt.le.trans
    ((le_max_right J Q).trans ((le_max_left _ _).trans (le_max_right _ _))))
  have hw := hrate (h.common_lt.le.trans
    ((le_max_left w B).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have hb' := hrate (hb.trans
    ((le_max_right w B).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have hwidth : width * n = k*k*(x*n+x*n) + 3*(x*n) := by unfold width; ring
  have hsrc : L.messageLen k + b ≤ width * n := by
    unfold PacketLengths.messageLen
    have := Nat.mul_le_mul_left (k*k) (Nat.add_le_add ha hd)
    omega
  have hsmall : x*n + x*n ≤ width * n := by omega
  have hpow {t : ℕ} (ht : t ≤ x*n + x*n) : 2^t ≤ (2 : ℕ)^(width*n) :=
    Nat.pow_le_pow_right (by decide) (ht.trans hsmall)
  refine ⟨⟨label ?_, fun i => label ?_, fun i => label ?_, label ?_, label ?_,
    fun i => label ?_, fun i => label ?_, label ?_, label ?_⟩⟩
  · rw [Fintype.card_prod, L.card_message k h.core_le_a h.core_le_d, card_payloadBits, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) hsrc
  · rw [(card_payloadPair _ _ (h.core_le_a i)).1]
    exact hpow (by omega)
  · rw [(card_payloadPair _ _ (h.core_le_d i)).2]
    exact hpow (by omega)
  · rw [L.card_common]
    exact hpow (by omega)
  · rw [card_payloadBits]
    exact hpow (by omega)
  · rw [(card_payloadPair _ _ (h.core_le_d i)).1]
    exact hpow (by omega)
  · rw [(card_payloadPair _ _ (h.core_le_a i)).2]
    exact hpow (by omega)
  · rw [Fintype.card_prod, card_payloadBits, card_payloadBits, ← pow_add]
    exact hpow (Nat.add_le_add hj hq)
  · rw [card_payloadBits]
    exact hpow (by omega)

end Networks.Exact
#print axioms Networks.Exact.exists_broadcast_width
