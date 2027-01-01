import Networks.GapScale

/-! Effective selection of the copy count, terminal configuration and exact
network size in the arbitrary gain-ceiling reduction. -/

namespace Networks.GapScaled

open GapScale

def baseUsers (slots cliques : ℕ) : ℕ := cliques * slots * 2

def finalSize (lower k₀ : ℕ) : ℕ := sizeChoice k₀ lower

def copyCount (G : ℕ → ℕ) (lower k₀ : ℕ) : ℕ :=
  copies (finalSize lower k₀) (G (finalSize lower k₀)) k₀

def userCount (G : ℕ → ℕ) (lower k₀ : ℕ) : ℕ := k₀ * copyCount G lower k₀

def bankCount (G : ℕ → ℕ) (lower k₀ : ℕ) : ℕ :=
  if terminalGain (userCount G lower k₀) ≤ G (finalSize lower k₀) then 0
  else bankSize (userCount G lower k₀)

def padCount (G : ℕ → ℕ) (lower k₀ : ℕ) : ℕ :=
  finalSize lower k₀ - (2 * bankCount G lower k₀ + 6 * userCount G lower k₀ + 2)

theorem userCount_copies (G : ℕ → ℕ) (lower slots cliques : ℕ) :
    userCount G lower (baseUsers slots cliques) =
      baseUsers slots (copyCount G lower (baseUsers slots cliques) * cliques) := by
  simp only [userCount, baseUsers]
  ring

theorem selected_nodes (G : ℕ → ℕ) (lower k₀ : ℕ) :
    2 * bankCount G lower k₀ + 6 * userCount G lower k₀ + 2 =
      nodes (userCount G lower k₀) (G (finalSize lower k₀)) := by
  unfold bankCount nodes
  split <;> simp

theorem selected_positivity (G : ℕ → ℕ) (hG : ∀ N, 1 ≤ G N)
    (lower : ℕ) {k₀ : ℕ} (hk : 0 < k₀) :
    0 < copyCount G lower k₀ ∧ 0 < userCount G lower k₀ ∧ 0 < padCount G lower k₀ := by
  have hs := (sizeChoice_spec G k₀ lower (hG _)).2
  exact ⟨copies_pos hk hs, users_pos hk hs,
    by rw [padCount, selected_nodes]; exact (padding_count hk hs).1⟩

theorem selected_count (G : ℕ → ℕ) (hG : ∀ N, 1 ≤ G N)
    (lower : ℕ) {k₀ : ℕ} (hk : 0 < k₀) :
    2 * bankCount G lower k₀ + 6 * userCount G lower k₀ + 2 + padCount G lower k₀ =
      finalSize lower k₀ := by
  unfold padCount
  rw [selected_nodes]
  exact (padding_count hk (sizeChoice_spec G k₀ lower (hG _)).2).2

theorem selected_ceiling (G : ℕ → ℕ) (lower k₀ : ℕ)
    (hm : bankCount G lower k₀ = 0) :
    terminalGain (userCount G lower k₀) ≤ G (finalSize lower k₀) := by
  unfold bankCount at hm
  split at hm
  · assumption
  · simp [bankSize] at hm

theorem selected_bank (G : ℕ → ℕ) (lower k₀ : ℕ) :
    bankCount G lower k₀ = 0 ∨ bankCount G lower k₀ = bankSize (userCount G lower k₀) := by
  unfold bankCount
  split <;> simp

theorem selected_gap (G : ℕ → ℕ) (hG : ∀ N, 1 ≤ G N)
    (lower : ℕ) {k₀ : ℕ} (hk : 0 < k₀) {η : ℝ} (hη : 0 ≤ η) :
    η * (scale (finalSize lower k₀) (G (finalSize lower k₀)) : ℝ) / 32 ≤
      η * (userCount G lower k₀ : ℝ) :=
  gap_nats hη hk (sizeChoice_spec G k₀ lower (hG _)).2

theorem baseUsers_comp (slots : ℕ) : Computable (baseUsers slots) :=
  Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.to_comp.comp Computable.id (Computable.const slots))
    (Computable.const 2)

theorem finalSize_comp (lower : ℕ) : Computable (finalSize lower) := computable_sizeChoice lower

theorem copyCount_comp {G : ℕ → ℕ} (hG : Computable G) (lower : ℕ) :
    Computable (copyCount G lower) := computable_copies hG lower

theorem userCount_comp {G : ℕ → ℕ} (hG : Computable G) (lower : ℕ) :
    Computable (userCount G lower) := computable_users hG lower

private theorem powTwo_comp : Computable (fun k : ℕ => 2 ^ k) :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp (Computable.const 2) Computable.id

theorem terminalGain_comp : Computable terminalGain := by
  unfold terminalGain
  exact powTwo_comp.comp (Primrec.nat_div.to_comp.comp (Primrec.succ.to_comp) (.const 2))

theorem bankSize_comp : Computable bankSize :=
  Primrec.nat_add.to_comp.comp powTwo_comp (.const 4)

theorem bankCount_comp {G : ℕ → ℕ} (hG : Computable G) (lower : ℕ) :
    Computable (bankCount G lower) := by
  have hu := userCount_comp hG lower
  have hB := hG.comp (finalSize_comp lower)
  have he := Primrec.nat_le.decide.to_comp.comp (terminalGain_comp.comp hu) hB
  exact (he.cond (.const 0) (bankSize_comp.comp hu)).of_eq fun _ => by
    simp only [bankCount, decide_eq_true_eq, Bool.cond_eq_ite]

theorem padCount_comp {G : ℕ → ℕ} (hG : Computable G) (lower : ℕ) :
    Computable (padCount G lower) := by
  have hb := Primrec.nat_mul.to_comp.comp (.const 2) (bankCount_comp hG lower)
  have hu := Primrec.nat_mul.to_comp.comp (.const 6) (userCount_comp hG lower)
  have hused := Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp hb hu) (.const 2)
  exact Primrec.nat_sub.to_comp.comp (finalSize_comp lower) hused

end Networks.GapScaled

#print axioms Networks.GapScaled.selected_count
#print axioms Networks.GapScaled.padCount_comp
