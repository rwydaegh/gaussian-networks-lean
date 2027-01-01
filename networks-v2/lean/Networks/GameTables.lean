import Networks.GamePacking
import Networks.GameAccess
/-! Effective bounded-degree tests, from the formal halting reduction
and the twelve-generator expansion certificate. -/

noncomputable section
namespace Networks.Game
open Capacity GameLoss GamePorts Packing
open Nat.Partrec (Code)
open scoped Classical

variable {d : ℕ} {κ : ℝ} {P : Code → PortData 16 d κ}

def number (e : ℕ) := Denumerable.ofNat Code e

private theorem number_comp : Computable number := Computable.ofNat Code

abbrev count (P : Code → PortData 16 d κ) (e : ℕ) := Count (P (number e))

def tests (a : GameAccess.Access P) (e : ℕ) :
    Test (Fin (count P e)) (fun _ => Fin 16) 32 :=
  packingTest (P (number e)) (a.index (number e))

private def colorCode (a : GameAccess.Access P) (u : ℕ × ℕ × ℕ) : ℕ :=
  if a.left (number u.1, u.2.1) then u.2.2 else 16 + u.2.2

private theorem color_comp (a : GameAccess.Access P) : Computable (colorCode a) := by
  have hc : Computable (fun u : ℕ × ℕ × ℕ => a.left (number u.1, u.2.1)) :=
    a.left_comp.comp ((number_comp.comp Computable.fst).pair
      (Computable.fst.comp Computable.snd))
  have hs : Computable (fun u : ℕ × ℕ × ℕ => u.2.2) := Computable.snd.comp Computable.snd
  refine (Computable.cond hc hs (Primrec.nat_add.to_comp.comp (Computable.const 16) hs)).of_eq ?_
  intro u
  unfold colorCode
  cases a.left (number u.1, u.2.1) <;> rfl

def tables (a : GameAccess.Access P) : TestAccess (tests a) where
  count_comp := a.size_comp.comp number_comp
  H u := a.adj (number u.1,u.2)
  color := colorCode a
  forbidden u := a.bad (number u.1,u.2)
  H_comp := a.adj_comp.comp ((number_comp.comp Computable.fst).pair Computable.snd)
  color_comp := color_comp a
  forbidden_comp := a.bad_comp.comp ((number_comp.comp Computable.fst).pair Computable.snd)
  H_iff := by
    intro e x y
    unfold count Count at x y
    simpa only [tests, packingTest, count, Count, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.apply_symm_apply] using a.adj_eq (number e)
        ((a.index (number e)).symm x) ((a.index (number e)).symm y)
  color_eq := by
    intro e x b
    unfold count Count at x
    have h := a.left_eq (number e) ((a.index (number e)).symm x)
    rw [Equiv.apply_symm_apply] at h
    simp only [tests, packingTest, count, Count, hue, colorCode, h]
    split <;> rfl
  forbidden_iff := by
    intro e x y i j
    unfold count Count at x y
    simpa only [tests, packingTest, count, Count, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.apply_symm_apply] using a.bad_eq (number e)
        ((a.index (number e)).symm x) ((a.index (number e)).symm y) i j

end Networks.Game
