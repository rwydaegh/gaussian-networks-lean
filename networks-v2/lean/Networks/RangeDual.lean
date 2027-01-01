import Networks.RangePriced

/-! The identity and calibrated responses use the same nominal contacts. -/

namespace Networks.Range

variable {k : ℕ}

structure DualData (H₀ : ScalarIC (Fin k)) (T C₀ K : ℝ) extends NominalData H₀ T C₀ K where
  identityEffective : SegmentUpperApprox
    (fun h j z => branchRate h j + (vertical h j).rate L h z)

def DualFamily (H₀ : ScalarIC (Fin k)) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ T C₀ K : ℝ,
    0 < T ∧ T < δ ∧ T < 1 / (40 * (k : ℝ)) ∧
    0 ≤ C₀ ∧ C₀ ≤ 3 * (k : ℝ) * T / 4 ∧ 0 ≤ K ∧
    Nonempty (DualData H₀ T C₀ K)

theorem DualFamily.nominal {H₀ : ScalarIC (Fin k)} (hd : DualFamily H₀) :
    NominalFamily H₀ := by
  intro δ hδ
  obtain ⟨T,C₀,K,h1,h2,h3,h4,h5,h6,⟨d⟩⟩ := hd δ hδ
  exact ⟨T,C₀,K,h1,h2,h3,h4,h5,h6,⟨d.toNominalData⟩⟩

end Networks.Range

