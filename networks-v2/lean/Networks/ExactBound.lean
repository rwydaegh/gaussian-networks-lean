import Networks.ExactCalculus
import Networks.ExactAccounting
import Networks.RelayModel

/-!
The operational capacity formula follows from the per-code entropy
accounts and achievability at the optimizing power split.
-/

noncomputable section

namespace Networks.Exact

open Set

variable {k : ℕ} {a d C K w l u g p pstar R T₁ : ℝ}

/-- The accounting loss bounds the rate by the scalar envelope, whose
maximum occurs at the root of the common-link rate equation. -/
theorem rate_le_of_accounts {P : Accounting.Profile (Accounting.Obs k k)}
    (hk : 0 < k) (hK : 0 ≤ K) (hl : 0 < l) (hu : 0 < u)
    (hslope : Real.sqrt 3 * (u / l) < (k : ℝ) / ((k : ℝ) + 5 + 3 * K))
    (hp : p ∈ Icc 0 1) (hstar : pstar ∈ Icc 0 (2 / 3))
    (hroot : j l pstar + w - f l u pstar = (k : ℝ) * d - C)
    (h : AccountingInputs P a d C K w (j l p) (f l u p) R T₁) :
    R ≤ baseRate k a d + f l u pstar := by
  obtain ⟨hslack, hgap⟩ := exact_accounting h hK
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hden : 0 < (k : ℝ) + 5 + 3 * K := by positivity
  let x := (k : ℝ) * d - C - w + f l u p - j l p
  have hmax : (k : ℝ) * max x 0 ≤ ((k : ℝ) + 5 + 3 * K) * slack k a d (f l u p) R := by
    by_cases hx : 0 ≤ x
    · rw [max_eq_left hx]
      exact hgap
    · rw [max_eq_right (le_of_not_ge hx), mul_zero]
      exact mul_nonneg hden.le hslack
  have hpenalty : (k : ℝ) / ((k : ℝ) + 5 + 3 * K) * max x 0 ≤
      slack k a d (f l u p) R := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hden, mul_comm (slack k a d (f l u p) R)]
    exact hmax
  have henv := envelope_le (S := baseRate k a d) hl hu hslope hp hstar hroot
  change _ - (k : ℝ) / ((k : ℝ) + 5 + 3 * K) * max x 0 ≤ _ at henv
  unfold slack at hpenalty
  linarith only [hpenalty, henv]

/-- Passing the accounts for all finite expected-power codes to the
operational converse yields the capacity in both power models. The
optional branch contributes D(g) through the supplied accounts. -/
theorem capacity_eq_of_accounts {ι : Type} [Fintype ι] (channel : RelayChannel ι)
    (hk : 0 < k) (hK : 0 ≤ K) (hl : 0 < l) (hu : 0 < u)
    (hslope : Real.sqrt 3 * (u / l) < (k : ℝ) / ((k : ℝ) + 5 + 3 * K))
    (hstar : pstar ∈ Icc 0 (2 / 3))
    (hroot : j l pstar + w - f l u pstar = (k : ℝ) * d - C)
    (hLower : channel.achievable (baseRate k a d + f l u pstar + D g))
    (hAccounts : ∀ (n : ℕ), 0 < n → ∀ c : RelayCode ι n, channel.average c →
      ∃ p ∈ Icc (0 : ℝ) 1, ∃ (P : Accounting.Profile (Accounting.Obs k k)) (T₁ : ℝ),
        AccountingInputs P a d C K w (j l p) (f l u p)
          (channel.messageInfo c / (n : ℝ) - D g) T₁) :
    channel.capacity = baseRate k a d + f l u pstar + D g ∧
      channel.averageCapacity = baseRate k a d + f l u pstar + D g := by
  apply channel.capacity_eq_of_bounds hLower
  intro n hn c hc
  obtain ⟨p, hp, P, T₁, hP⟩ := hAccounts n hn c hc
  have h := rate_le_of_accounts hk hK hl hu hslope hp hstar hroot hP
  linarith only [h]

end Networks.Exact
