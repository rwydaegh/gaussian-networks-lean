import Networks.EnumSearchCompare
import Networks.EnumSearchStream

/-!
For each finite certificate, enumerate all strict rational lower bounds on
its rate. The network input stays fixed while the certificate and rational
vary. The computational proof does not need a capacity bound.
-/

namespace Networks.Enum

open Capacity Filter
open scoped Topology

variable {γ α : Type*}

private def printCandidate (valid : γ × α → Bool) (k m n : γ × α → ℕ)
    (t : γ × α → QCode) (u : γ × α × QCode) : QCode :=
  let v := (u.1,u.2.1)
  cond (valid v) (cond (certificateBelow (k v) (m v) (n v) (t v) u.2.2)
    u.2.2 (0,0,0)) (0,0,0)

variable [Primcodable α] {valid : γ × α → Bool} {k m n : γ × α → ℕ} {t : γ × α → QCode}

/-- One algorithm for all network inputs. Output zero at stage zero. -/
def certificateStream (valid : γ × α → Bool) (k m n : γ × α → ℕ)
    (t : γ × α → QCode) : γ × ℕ → QCode :=
  lowerStream (printCandidate valid k m n t)

theorem certificateStream_comp [Primcodable γ]
    (hv : Computable valid) (hk : Computable k) (hm : Computable m) (hn : Computable n)
    (ht : Computable t) : Computable (certificateStream valid k m n t) := by
  have ha : Computable (fun u : γ × α × QCode => (u.1, u.2.1)) :=
    Computable.fst.pair (Computable.fst.comp Computable.snd)
  have hq : Computable (fun u : γ × α × QCode => u.2.2) := Computable.snd.comp Computable.snd
  exact lowerStream_comp (Computable.cond (hv.comp ha)
    (Computable.cond (certificateBelow_comp (hk.comp ha) (hm.comp ha) (hn.comp ha)
      (ht.comp ha) hq) hq (Computable.const (0,0,0))) (Computable.const (0,0,0)))

theorem certificateStream_mono (valid : γ × α → Bool) (k m n : γ × α → ℕ)
    (t : γ × α → QCode) (p : γ) :
    Monotone fun j => ((certificateStream valid k m n t (p,j)).val : ℝ) :=
  lowerStream_mono _ p

theorem certificateStream_zero (valid : γ × α → Bool) (k m n : γ × α → ℕ)
    (t : γ × α → QCode) (p : γ) :
    ((certificateStream valid k m n t (p,0)).val : ℝ) = 0 :=
  lowerStream_zero _ p

/-- On each valid network input the same stream has the prescribed supremum.
The soundness and density assumptions are local to the network. -/
theorem certificateStream_isLUB (p : γ) {C : ℝ} (hC : 0 ≤ C)
    (hupper : ∀ a, valid (p,a) = true →
      certSumRate (k (p,a)) (m (p,a)) (n (p,a)) (t (p,a)).val / Real.log 2 ≤ C)
    (hdense : ∀ y : ℝ, 0 ≤ y → y < C → ∃ a, valid (p,a) = true ∧
      y < certSumRate (k (p,a)) (m (p,a)) (n (p,a)) (t (p,a)).val / Real.log 2) :
    IsLUB (Set.range fun j => ((certificateStream valid k m n t (p,j)).val : ℝ)) C := by
  unfold certificateStream
  apply lowerStream_isLUB _ _ hC
  · rintro ⟨a,q⟩
    by_cases hv : valid (p,a) = true
    · by_cases hb : certificateBelow (k (p,a)) (m (p,a)) (n (p,a)) (t (p,a)) q = true
      · simpa only [printCandidate,hv,hb,Bool.cond_true] using
          ((certificateBelow_iff _ _ _ _ _).mp hb).le.trans (hupper a hv)
      · simp [printCandidate,hv,Bool.eq_false_iff.mpr hb,QCode.val,hC]
    · simp [printCandidate,Bool.eq_false_iff.mpr hv,QCode.val,hC]
  · intro y hy hyC
    obtain ⟨a,hv,hr⟩ := hdense y hy hyC
    obtain ⟨r,hyq,hq⟩ := exists_rat_btwn hr
    obtain ⟨q,rfl⟩ := QCode.surjective_val r
    have hb := (certificateBelow_iff _ _ _ _ _).mpr hq
    exact ⟨(a,q),by simpa only [printCandidate,hv,hb,Bool.cond_true] using hyq⟩

theorem certificateStream_spec (p : γ) {C : ℝ} (hC : 0 ≤ C)
    (hupper : ∀ a, valid (p,a) = true →
      certSumRate (k (p,a)) (m (p,a)) (n (p,a)) (t (p,a)).val / Real.log 2 ≤ C)
    (hdense : ∀ y : ℝ, 0 ≤ y → y < C → ∃ a, valid (p,a) = true ∧
      y < certSumRate (k (p,a)) (m (p,a)) (n (p,a)) (t (p,a)).val / Real.log 2) :
    Monotone (fun j => ((certificateStream valid k m n t (p,j)).val : ℝ)) ∧
    IsLUB (Set.range fun j => ((certificateStream valid k m n t (p,j)).val : ℝ)) C ∧
    Tendsto (fun j => ((certificateStream valid k m n t (p,j)).val : ℝ)) atTop (𝓝 C) := by
  have h := certificateStream_isLUB p hC hupper hdense
  have hm := certificateStream_mono valid k m n t p
  exact ⟨hm,h,tendsto_atTop_isLUB hm h⟩

/-- Uniform rational lower bounds specialize to a lower name at any one input. -/
theorem leftCE_of_uniform_certificates [Primcodable γ] (p : γ) {C : ℝ}
    (hv : Computable valid) (hk : Computable k) (hm : Computable m) (hn : Computable n)
    (ht : Computable t) (hC : 0 ≤ C)
    (hupper : ∀ a, valid (p,a) = true →
      certSumRate (k (p,a)) (m (p,a)) (n (p,a)) (t (p,a)).val / Real.log 2 ≤ C)
    (hdense : ∀ y : ℝ, 0 ≤ y → y < C → ∃ a, valid (p,a) = true ∧
      y < certSumRate (k (p,a)) (m (p,a)) (n (p,a)) (t (p,a)).val / Real.log 2) :
    LeftCE C :=
  ⟨fun j => certificateStream valid k m n t (p,j),
    (certificateStream_comp hv hk hm hn ht).comp ((Computable.const p).pair Computable.id),
    certificateStream_mono valid k m n t p, certificateStream_isLUB p hC hupper hdense⟩

end Networks.Enum
