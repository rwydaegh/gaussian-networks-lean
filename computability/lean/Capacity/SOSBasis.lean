import Capacity.SLGenerators

/-! The length-two words in the Netzer–Thom certificate basis. -/
namespace Capacity.SOSBasis

open Capacity.SLGenerators

private def labels : Array Label :=
  #[
    (⟨(0, 1), by decide⟩, true), (⟨(0, 1), by decide⟩, false),
    (⟨(0, 2), by decide⟩, true), (⟨(0, 2), by decide⟩, false),
    (⟨(1, 2), by decide⟩, true), (⟨(1, 2), by decide⟩, false),
    (⟨(1, 0), by decide⟩, true), (⟨(1, 0), by decide⟩, false),
    (⟨(2, 0), by decide⟩, true), (⟨(2, 0), by decide⟩, false),
    (⟨(2, 1), by decide⟩, true), (⟨(2, 1), by decide⟩, false)
  ]

private def label (i : Fin 12) : Label :=
  labels[i.val]'(by exact i.isLt)

private def alphabet (i : Fin 13) : Option Label :=
  if h : i.val = 0 then none else some (label ⟨i.val - 1, by omega⟩)

private def letter : Option Label → SLZ
  | none => 1
  | some x => generator ℤ x

private def flip : Option Label → Option Label
  | none => none
  | some x => some (x.1, !x.2)

private theorem letter_flip (x : Option Label) : letter (flip x) = (letter x)⁻¹ := by
  cases x with
  | none => simp [flip, letter]
  | some x => exact (inv_generator x).symm

/-- Each pair records the first occurrence of its matrix product in the nested
alphabet scan in `certificate/check.py`. Code zero represents the identity. -/
private def codes : Array (Fin 13 × Fin 13) :=
  #[
    (0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7),
    (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (1, 1), (1, 3), (1, 4),
    (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (1, 12),
    (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9),
    (2, 10), (2, 11), (2, 12), (3, 3), (3, 5), (3, 6), (3, 7), (3, 8),
    (3, 9), (3, 10), (3, 11), (3, 12), (4, 4), (4, 5), (4, 6), (4, 7),
    (4, 8), (4, 9), (4, 10), (4, 11), (4, 12), (5, 1), (5, 2), (5, 5),
    (5, 7), (5, 8), (5, 9), (5, 10), (5, 11), (5, 12), (6, 1), (6, 2),
    (6, 6), (6, 7), (6, 8), (6, 9), (6, 10), (6, 11), (6, 12), (7, 1),
    (7, 2), (7, 3), (7, 4), (7, 7), (7, 9), (7, 10), (7, 11), (7, 12),
    (8, 1), (8, 2), (8, 3), (8, 4), (8, 8), (8, 9), (8, 10), (8, 11),
    (8, 12), (9, 1), (9, 2), (9, 3), (9, 4), (9, 5), (9, 6), (9, 9),
    (9, 11), (9, 12), (10, 1), (10, 2), (10, 3), (10, 4), (10, 5), (10, 6),
    (10, 10), (10, 11), (10, 12), (11, 3), (11, 4), (11, 5), (11, 6), (11, 7),
    (11, 8), (11, 11), (12, 3), (12, 4), (12, 5), (12, 6), (12, 7), (12, 8),
    (12, 12)
  ]

private def code (i : Fin 121) : Fin 13 × Fin 13 :=
  codes[i.val]'(by exact i.isLt)

/-- The certificate basis in column order. -/
def b (i : Fin 121) : SLZ :=
  letter (alphabet (code i).1) * letter (alphabet (code i).2)

/-- The inverse basis word obtained by reversing its letters and changing signs. -/
def bi (i : Fin 121) : SLZ :=
  letter (flip (alphabet (code i).2)) * letter (flip (alphabet (code i).1))

theorem bi_eq (i : Fin 121) : bi i = (b i)⁻¹ := by
  simp only [bi, b, letter_flip, mul_inv_rev]

theorem h0 : b 0 = 1 := by
  change (1 : SLZ) * 1 = 1
  exact one_mul 1

private theorem first_codes (i : Fin 12) :
    code ⟨i.val + 1, by omega⟩ = (0, ⟨i.val + 1, by omega⟩) := by
  have h : ∀ i : Fin 12, code ⟨i.val + 1, by omega⟩ = (0, ⟨i.val + 1, by omega⟩) := by
    decide
  exact h i

private theorem label_image : Finset.univ.image label = Finset.univ := by
  decide

private theorem b_prefix (i : Fin 12) :
    b ⟨i.val + 1, by omega⟩ = generator ℤ (label i) := by
  simp [b, first_codes, alphabet, letter]

theorem hs : Finset.univ.image (fun i : Fin 12 => b ⟨i.val + 1, by omega⟩) = S := by
  simp only [b_prefix, S]
  change Finset.univ.image (generator ℤ ∘ label) = Finset.univ.image (generator ℤ)
  rw [← Finset.image_image, label_image]

private def letters : Option Label → List SLZ
  | none => []
  | some x => [generator ℤ x]

private theorem letters_prod (x : Option Label) : (letters x).prod = letter x := by
  cases x <;> simp [letters, letter]

private theorem letters_length (x : Option Label) : (letters x).length ≤ 1 := by
  cases x <;> simp [letters]

private theorem letters_mem (x : Option Label) (s : SLZ) (h : s ∈ letters x) : s ∈ S := by
  cases x with
  | none => simp [letters] at h
  | some x =>
    simp [letters] at h
    exact mem_S.mpr ⟨x, h.symm⟩

theorem word (i j : Fin 121) :
    ∃ w : List SLZ, w.prod = (b i)⁻¹ * b j ∧ w.length ≤ 4 ∧ ∀ s ∈ w, s ∈ S := by
  let a := flip (alphabet (code i).2)
  let c := flip (alphabet (code i).1)
  let d := alphabet (code j).1
  let e := alphabet (code j).2
  refine ⟨(letters a ++ letters c) ++ (letters d ++ letters e), ?_, ?_, ?_⟩
  · rw [← bi_eq]
    simp only [List.prod_append, letters_prod]
    rfl
  · simp only [List.length_append]
    have ha := letters_length a
    have hc := letters_length c
    have hd := letters_length d
    have he := letters_length e
    omega
  · intro s hs
    simp only [List.mem_append] at hs
    rcases hs with (ha | hc) | (hd | he)
    · exact letters_mem a s ha
    · exact letters_mem c s hc
    · exact letters_mem d s hd
    · exact letters_mem e s he

end Capacity.SOSBasis
