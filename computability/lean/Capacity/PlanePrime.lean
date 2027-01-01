import Capacity.PlaneSize
import Mathlib.Computability.Partrec

/-! A bounded search for an odd prime with the required plane size. -/

namespace Capacity.EffectivePlanes

private def properDivisor (n d : ℕ) : Prop :=
  2 ≤ d ∧ d < n ∧ n % d = 0

private instance (n d : ℕ) : Decidable (properDivisor n d) := by
  unfold properDivisor
  infer_instance

private theorem properDivisor_prim : PrimrecRel properDivisor :=
  (Primrec.nat_le.comp (Primrec.const 2) Primrec.snd).and
    ((Primrec.nat_lt.comp Primrec.snd Primrec.fst).and
      (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.fst Primrec.snd) (Primrec.const 0)))

private theorem natPrime_prim : PrimrecPred Nat.Prime := by
  have hd : Primrec (fun n : ℕ => n.findGreatest (properDivisor n)) :=
    Primrec.nat_findGreatest Primrec.id properDivisor_prim
  refine ((Primrec.nat_le.comp (Primrec.const 2) Primrec.id).and
    (Primrec.eq.comp hd (Primrec.const 0))).of_eq ?_
  intro n
  rw [Nat.prime_def_lt']
  constructor
  · rintro ⟨hn, hz⟩
    refine ⟨hn, fun d hd₂ hdn hdvd => ?_⟩
    have hproper : properDivisor n d := ⟨hd₂, hdn, Nat.mod_eq_zero_of_dvd hdvd⟩
    have hle := Nat.le_findGreatest hdn.le hproper
    omega
  · rintro ⟨hn, hprime⟩
    refine ⟨hn, ?_⟩
    by_contra hne
    obtain ⟨hd₂, hdn, hmod⟩ := Nat.findGreatest_of_ne_zero rfl hne
    exact hprime _ hd₂ hdn (Nat.dvd_of_mod_eq_zero hmod)

private def acceptable (h p : ℕ) : Prop :=
  p.Prime ∧ 3 ≤ p ∧ h ≤ p^2 + p + 1 ∧ p^2 + p + 1 ≤ 21*h

private instance (h p : ℕ) : Decidable (acceptable h p) := by
  unfold acceptable
  infer_instance

private theorem acceptable_prim : PrimrecRel acceptable := by
  have hs : Primrec (fun t : ℕ × ℕ => t.2^2 + t.2 + 1) := by
    simp only [pow_two]
    exact Primrec.succ.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp Primrec.snd Primrec.snd) Primrec.snd)
  exact (natPrime_prim.comp Primrec.snd).and
    ((Primrec.nat_le.comp (Primrec.const 3) Primrec.snd).and
      ((Primrec.nat_le.comp Primrec.fst hs).and
        (Primrec.nat_le.comp hs (Primrec.nat_mul.comp (Primrec.const 21) Primrec.fst))))

/-- The largest acceptable prime within the size bound, or zero if none exists. -/
def prime (h : ℕ) : ℕ :=
  (21*h).findGreatest (acceptable h)

theorem prime_comp : Computable prime :=
  (Primrec.nat_findGreatest (Primrec.nat_mul.comp (Primrec.const 21) Primrec.id)
    acceptable_prim).to_comp

theorem prime_spec (h : ℕ) (hh : 0 < h) :
    (prime h).Prime ∧ 3 ≤ prime h ∧ h ≤ (prime h)^2 + prime h + 1 ∧
      (prime h)^2 + prime h + 1 ≤ 21*h := by
  obtain ⟨p, hp⟩ := Capacity.plane_size h hh
  exact Nat.findGreatest_spec (show p ≤ 21*h by have := hp.2.2.2; omega)
    (show acceptable h p from hp)

end Capacity.EffectivePlanes
