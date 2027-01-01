import Networks.EnumEffectiveEstimate
import Networks.EnumGauss

/-! Effective lower approximation for the Gaussian mass of finite path certificates. -/
noncomputable section
namespace Networks.Enum.Table

open Capacity Filter
open scoped Topology

/-- All input sizes are supplied as naturals, including the receiver count. -/
def massTestRaw : ℕ → Table × QCode × ℕ → Bool := compareMass gaussLower

theorem massTestRaw_comp : Computable₂ massTestRaw :=
  compareMass_comp gaussLower_comp

variable (ι : Type) [Fintype ι]

def massLower : Table → ℕ → QCode := rawLower gaussLower (Fintype.card (Option ι))

theorem massLower_comp : Computable₂ (massLower ι) := by
  have hh : Computable (fun p : Table × ℕ => (Fintype.card (Option ι), p)) :=
    (Computable.const _).pair Computable.id
  have hc := (rawLower_comp gaussLower_comp).comp hh
  exact Computable₂.mk hc

theorem massLower_le (r : Table) (k : ℕ) :
    ((massLower ι r k).val : ℝ) ≤ mass r.m (paths ι r) :=
  rawLower_le (g := gaussLower) gaussLower_spec ι r k

theorem massLower_tendsto (r : Table) :
    Tendsto (fun k => ((massLower ι r k).val : ℝ)) atTop (𝓝 (mass r.m (paths ι r))) :=
  rawLower_tendsto (g := gaussLower) gaussLower_spec ι r

def massTest : Table × QCode × ℕ → Bool := massTestRaw (Fintype.card (Option ι))

theorem massTest_comp : Computable (massTest ι) :=
  massTestRaw_comp.comp (Computable.const (Fintype.card (Option ι))) Computable.id

/-- A single finite witness certifies each true strict lower bound. -/
theorem massTest_iff (r : Table) (t : QCode) :
    (∃ k, massTest ι (r,t,k) = true) ↔ 1 - (t.val : ℝ) < mass r.m (paths ι r) :=
  compareMass_iff (g := gaussLower) gaussLower_spec ι r t

end Networks.Enum.Table
