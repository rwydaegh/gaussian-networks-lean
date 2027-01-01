import Networks.EnumCertificates
import Networks.EnumSyntax
import Networks.EnumEffectiveBy
import Networks.EnumSearchUnits

/-!
One total computable stream for all networks. The input is a rational
gain matrix with one distinguished index, used for the source column and
sink row. No topological ordering or bound on capacity enters the program.
-/
noncomputable section

namespace Networks.Enum

open Capacity Filter
open scoped Topology

abbrev Request := Table × QCode × ℕ

/-- Check the finite relay constraints and then test that the Gaussian mass
of the listed successful paths is strictly greater than one minus the
declared error threshold. -/
def accept (u : Table.Net × Request) : Bool :=
  Table.test u.1 u.2.1 && Table.massTestRaw u.1.1 u.2

theorem accept_comp : Computable accept :=
  Primrec.and.to_comp.comp
    (Table.test_comp.comp Computable.fst (Computable.fst.comp Computable.snd))
    (Table.massTestRaw_comp.comp (Computable.fst.comp Computable.fst) Computable.snd)

/-- The rational bit-rate lower bounds, including the initial value zero. -/
def bitBounds : Table.Net × ℕ → QCode :=
  certificateStream accept (fun _ => 1) (fun u => u.2.1.m)
    (fun u => u.2.1.n) (fun u => u.2.2.1)

theorem bitBounds_comp : Computable bitBounds :=
  certificateStream_comp accept_comp (Computable.const 1)
    (Table.m_comp.comp (Computable.fst.comp Computable.snd))
    (Table.n_comp.comp (Computable.fst.comp Computable.snd))
    (Computable.fst.comp (Computable.snd.comp Computable.snd))

theorem bitBounds_zero (d : Table.Net) : ((bitBounds (d,0)).val : ℝ) = 0 :=
  certificateStream_zero _ _ _ _ _ _

theorem bitBounds_mono (d : Table.Net) :
    Monotone fun j => ((bitBounds (d,j)).val : ℝ) :=
  certificateStream_mono _ _ _ _ _ _

variable {ι : Type} [Fintype ι] {H : FullRelayChannel ι} {d : Table.Net}

/-- An input may use any enumeration of the relays and any rational codes
for the exact gains. The index of the sink row must be the source column. -/
def Represents (d : Table.Net) (H : FullRelayChannel ι) : Prop :=
  ∃ e : Option ι ≃ Fin d.1, d.2.1 = (e none).val ∧
    ∀ i j, (Table.coeff d (e i).val (e j).val).val = Table.gain H i j

theorem represents_network (H : FullRelayChannel ι) : Represents (Table.network H) H :=
  ⟨Table.nodeEquiv ι, rfl, Table.network_coeff H⟩

private theorem accept_iff (e : Option ι ≃ Fin d.1) (h0 : d.2.1 = (e none).val)
    (hg : ∀ i j, (Table.coeff d (e i).val (e j).val).val = Table.gain H i j)
    (r : Table) (t : QCode) :
    (∃ k, accept (d,r,t,k) = true) ↔
      Valid H r.m (Table.pathsBy d e r) ∧
      1 - (t.val : ℝ) < mass r.m (Table.pathsBy d e r) := by
  simp only [accept, Bool.and_eq_true, exists_and_left, Table.test_iff H d e h0 hg,
    Table.massTestRaw_iff_by d e r t]

theorem accept_bound (h : Represents d H) (a : Request) (ha : accept (d,a) = true) :
    certRate a.1.m a.1.n a.2.1.val ≤ H.capacity / Real.log 2 := by
  obtain ⟨e,h0,hg⟩ := h
  obtain ⟨r,t,k⟩ := a
  obtain ⟨v,ht⟩ := (accept_iff e h0 hg r t).mp ⟨k,ha⟩
  exact certificate_bound v ht

theorem accept_dense (h : Represents d H) {y : ℝ} (hy : 0 ≤ y)
    (hyC : y < H.capacity / Real.log 2) :
    ∃ a : Request, accept (d,a) = true ∧ y < certRate a.1.m a.1.n a.2.1.val := by
  obtain ⟨e,h0,hg⟩ := h
  obtain ⟨m,n,N,p,t,v,hm,hr⟩ := certificates_dense hy hyC
  have hex : ∃ k, accept (d,Table.encodeBy d e m p,t,k) = true := by
    rw [accept_iff e h0 hg, Table.pathsBy_encodeBy]
    exact ⟨v,hm⟩
  obtain ⟨k,hk⟩ := hex
  exact ⟨(Table.encodeBy d e m p,t,k),hk,hr⟩

theorem bitBounds_spec (h : Represents d H) :
    StreamAt bitBounds d (H.capacity / Real.log 2) := by
  refine ⟨bitBounds_mono d, ?_⟩
  unfold bitBounds
  refine certificateStream_isLUB d H.capacity_bits_nonneg ?_ ?_
  · intro a ha
    simpa only [certRate_eq] using accept_bound h a ha
  · intro y hy hyC
    simpa only [certRate_eq] using accept_dense h hy hyC

/-- The algorithms for the two units work uniformly for all matrix
dimensions, rational gains and direct links. -/
theorem uniform_enumeration :
    ∃ bits nats : Table.Net × ℕ → QCode, Computable bits ∧ Computable nats ∧
      ∀ (ι : Type) [Fintype ι] (H : FullRelayChannel ι) (d : Table.Net),
        Represents d H →
          StreamAt bits d (H.capacity / Real.log 2) ∧ StreamAt nats d H.capacity ∧
          StreamAt bits d (H.averageCapacity / Real.log 2) ∧ StreamAt nats d H.averageCapacity := by
  obtain ⟨g,hg,hg'⟩ := uniform_nats_of_bits bitBounds_comp
  refine ⟨bitBounds,g,bitBounds_comp,hg,?_⟩
  intro ι _ H d hd
  rw [H.averageCapacity_eq_capacity]
  have hb := bitBounds_spec hd
  have hn := hg' d _ H.capacity_nonneg hb
  exact ⟨hb,hn,hb,hn⟩

end Networks.Enum

#print axioms Networks.Enum.uniform_enumeration
