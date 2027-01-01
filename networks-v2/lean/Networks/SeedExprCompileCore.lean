import Networks.MatrixCompileArithmetic

/-! Register allocation and idle-tape bounds for the arithmetic-expression compiler. -/

namespace Networks.SeedExprCompile

open Networks.MatrixCompile.Command (Values Exec setReg)
open Networks.MatrixCompile (Command)

variable {ι κ σ : Type} [DecidableEq κ]

/-- The used work prefix is clean and disjoint from the destination and inputs. -/
structure Ready (src : ι → κ) (dst : κ) (work : ℕ → κ) (s : ℕ) (v : Values κ) : Prop where
  source_dst : ∀ i, src i ≠ dst
  work_inj : ∀ i j, i < s → j < s → work i = work j → i = j
  work_dst : ∀ i < s, work i ≠ dst
  source_work : ∀ i j, j < s → src i ≠ work j
  work_zero : ∀ i < s, v (work i) = 0

/-- Two local operands and at most four local arithmetic scratch registers. -/
def tail (work : ℕ → κ) (i : ℕ) : κ := work (i + 6)

omit [DecidableEq κ] in
theorem Ready.work_ne {src : ι → κ} {dst : κ} {work : ℕ → κ} {s : ℕ} {v : Values κ}
    (h : Ready src dst work s v) {i j : ℕ} (hi : i < s) (hj : j < s) (hne : i ≠ j) :
    work i ≠ work j := fun he => hne (h.work_inj i j hi hj he)

omit [DecidableEq κ] in
theorem Ready.withValues {src : ι → κ} {dst : κ} {work : ℕ → κ} {s : ℕ} {v v' : Values κ}
    (h : Ready src dst work s v) (hz : ∀ i < s, v' (work i) = 0) :
    Ready src dst work s v' :=
  ⟨h.source_dst, h.work_inj, h.work_dst, h.source_work, hz⟩

theorem Ready.setDst {src : ι → κ} {dst : κ} {work : ℕ → κ} {s : ℕ} {v : Values κ}
    (h : Ready src dst work s v) (x : ℕ) : Ready src dst work s (setReg v dst x) :=
  h.withValues fun i hi => by rw [Command.setReg_other _ (h.work_dst i hi), h.work_zero i hi]

omit [DecidableEq κ] in
theorem Ready.tailSame {src : ι → κ} {dst : κ} {work : ℕ → κ} {s k : ℕ} {v : Values κ}
    (h : Ready src dst work s v) (hk : k + 6 ≤ s) : Ready src dst (tail work) k v where
  source_dst := h.source_dst
  work_inj := by
    intro i j hi hj he
    have he' := h.work_inj (i + 6) (j + 6) (by omega) (by omega) he
    omega
  work_dst := fun i hi => h.work_dst (i + 6) (by omega)
  source_work := fun x i hi => h.source_work x (i + 6) (by omega)
  work_zero := fun i hi => h.work_zero (i + 6) (by omega)

omit [DecidableEq κ] in
theorem Ready.tailSlot {src : ι → κ} {dst : κ} {work : ℕ → κ} {s k j : ℕ} {v : Values κ}
    (h : Ready src dst work s v) (hk : k + 6 ≤ s) (hj : j < 6) :
    Ready src (work j) (tail work) k v := by
  have p := h.tailSame hk
  refine ⟨fun i => h.source_work i j (by omega), p.work_inj, ?_, p.source_work, p.work_zero⟩
  intro i hi
  exact h.work_ne (by omega : i + 6 < s) (by omega : j < s) (by omega : i + 6 ≠ j)

theorem Ready.tailSlotAfter {src : ι → κ} {dst : κ} {work : ℕ → κ} {s k j l : ℕ}
    {v : Values κ} (h : Ready src dst work s v) (hk : k + 6 ≤ s) (hj : j < 6)
    (hl : l < 6) (x : ℕ) : Ready src (work j) (tail work) k (setReg v (work l) x) := by
  apply (h.tailSlot hk hj).withValues
  intro i hi
  change setReg v (work l) x (work (i + 6)) = 0
  rw [Command.setReg_other _ (h.work_ne (by omega : i + 6 < s) (by omega : l < s)
    (by omega : i + 6 ≠ l))]
  exact h.work_zero (i + 6) (by omega)

/-- An execution with only idle ticks, bounded by `B`. -/
def RunsWithin (c : Command κ σ) (v w : Values κ) (B : ℕ) : Prop :=
  ∃ t : ℕ, Exec c v (List.replicate t .idle) w ∧ t ≤ B

theorem RunsWithin.of_exec {c : Command κ σ} {v w : Values κ} {t B : ℕ}
    (h : Exec c v (List.replicate t .idle) w) (hb : t ≤ B) : RunsWithin c v w B :=
  ⟨t, h, hb⟩

theorem RunsWithin.le {c : Command κ σ} {v w : Values κ} {B C : ℕ}
    (h : RunsWithin c v w B) (hBC : B ≤ C) : RunsWithin c v w C := by
  obtain ⟨t, he, ht⟩ := h
  exact ⟨t, he, ht.trans hBC⟩

theorem RunsWithin.seq {p q : Command κ σ} {u v w : Values κ} {A B : ℕ}
    (hp : RunsWithin p u v A) (hq : RunsWithin q v w B) :
    RunsWithin (.seq p q) u w (A + B) := by
  obtain ⟨t, hp, ht⟩ := hp
  obtain ⟨s, hq, hs⟩ := hq
  exact ⟨t+s, by rw [List.replicate_add]; exact hp.seq hq, Nat.add_le_add ht hs⟩

/-- A natural-valued bound is polynomial for nonnegative integer inputs. -/
def PolynomialBound (f : ℕ → ℕ) : Prop := ∃ C k : ℕ, ∀ M, f M ≤ C * (M+1)^k

namespace PolynomialBound

theorem const (n : ℕ) : PolynomialBound (fun _ => n) := ⟨n, 0, by simp⟩

theorem identity : PolynomialBound id := ⟨1, 1, by simp⟩

theorem of_le {f g : ℕ → ℕ} (hg : PolynomialBound g) (h : ∀ n, f n ≤ g n) :
    PolynomialBound f := by
  obtain ⟨C, k, hk⟩ := hg
  exact ⟨C, k, fun n => (h n).trans (hk n)⟩

theorem add {f g : ℕ → ℕ} (hf : PolynomialBound f) (hg : PolynomialBound g) :
    PolynomialBound (fun x => f x + g x) := by
  obtain ⟨C, k, hf⟩ := hf
  obtain ⟨D, l, hg⟩ := hg
  refine ⟨C+D, max k l, fun n => ?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add
    ((hf n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_left _ _))))
    ((hg n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right _ _))))

theorem mul {f g : ℕ → ℕ} (hf : PolynomialBound f) (hg : PolynomialBound g) :
    PolynomialBound (fun x => f x * g x) := by
  obtain ⟨C, k, hf⟩ := hf
  obtain ⟨D, l, hg⟩ := hg
  refine ⟨C*D, k+l, fun n => ?_⟩
  rw [pow_add]
  calc
    _ ≤ (C * (n+1)^k) * (D * (n+1)^l) := Nat.mul_le_mul (hf n) (hg n)
    _ = _ := by ring

theorem sq {f : ℕ → ℕ} (hf : PolynomialBound f) : PolynomialBound (fun x => f x ^ 2) := by
  simpa only [pow_two] using hf.mul hf

end PolynomialBound
end Networks.SeedExprCompile
