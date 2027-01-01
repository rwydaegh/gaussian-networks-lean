import Networks.DoveSoftCatalog
import Networks.DoveCatalogWire
import Networks.DoveIndicators

/-! Transport exact questions to the soft catalog and admit bounded reading errors. -/

namespace Networks.Dove.SoftFamily

open Capacity.Edge Contexts

noncomputable section

variable {V I : Type} [Fintype V] {n : I → ℕ}
variable (F : SoftFamily V I n) (N : ℕ) (r : V)

/-- An exact catalog question is admitted by the soft catalog with all of its comparisons. -/
private theorem exact_question (c : F.toFamily.Question N) :
    ∃ c' : F.Question N,
      ∃ e : ↥((F.toFamily.catalog N r).fibre c) ≃ ↥((F.catalog N r).fibre c'),
        ∀ v b o, (F.toFamily.catalog N r).inconsistent v b o.val →
          (F.catalog N r).inconsistent v b (e o).val := by
  have hsize : c.size ≤ N := Nat.le_of_lt_succ c.val.1.isLt
  have hcard : Fintype.card (Fin c.size) ≤ N := by simpa only [Fintype.card_fin] using hsize
  have hJ (i : I) : ∃ J : Joint (Fin c.size) (n i), ∀ v b o, c.bad v b o →
      F.X i v * J.Y o = if b then 0 else J.Y o := c.property i
  obtain ⟨c', e', he'⟩ := F.admit_question N r hcard c.bad hJ
  let e := F.toFamily.fibreEquiv N r c
  refine ⟨c', e.symm.trans e', ?_⟩
  intro v b o h
  have hv := congrArg Subtype.val (e.apply_symm_apply o)
  rw [← hv] at h
  exact he' v b (e.symm o) h

/-- Construct the wiring from comparisons on labelled outcomes. -/
private theorem wiring_of_labels {Ω A : Type} (coord : A → V) (bit : Ω → A → Bool)
    (c : F.Question N) (e : Ω ≃ ↥((F.catalog N r).fibre c))
    (h : ∀ o a, (F.catalog N r).inconsistent (coord a) (!(bit o a)) (e o).val) :
    ∃ W : BooleanWiring (D := F.catalog N r) coord,
      ∃ e' : Ω ≃ ↥((F.catalog N r).fibre W.question), ∀ o, W.bit (e' o) = bit o := by
  let W : BooleanWiring (D := F.catalog N r) coord := {
    question := c
    bit o := bit (e.symm o)
    opposite o a := by
      simpa only [e.apply_symm_apply] using h (e.symm o) a }
  refine ⟨W, e, fun o => ?_⟩
  change bit (e.symm (e o)) = bit o
  rw [e.symm_apply_apply]

private theorem lift_wiring {A : Type} {coord : A → V}
    (W : BooleanWiring (D := F.toFamily.catalog N r) coord) :
    ∃ W' : BooleanWiring (D := F.catalog N r) coord,
      ∃ e : ↥((F.toFamily.catalog N r).fibre W.question) ≃
          ↥((F.catalog N r).fibre W'.question),
        ∀ o, W'.bit (e o) = W.bit o := by
  obtain ⟨c, e, he⟩ := F.exact_question N r W.question
  exact F.wiring_of_labels N r coord W.bit c e
    (fun o a => he (coord a) (!(W.bit o a)) o (W.opposite o a))

private theorem lift_wiring_property {A : Type} {coord : A → V}
    (W : BooleanWiring (D := F.toFamily.catalog N r) coord)
    {P : (A → Bool) → Prop} (hp : ∀ o, P (W.bit o)) :
    ∃ W' : BooleanWiring (D := F.catalog N r) coord, ∀ o, P (W'.bit o) := by
  obtain ⟨W', e, he⟩ := F.lift_wiring N r W
  refine ⟨W', fun o => ?_⟩
  obtain ⟨a, rfl⟩ := e.surjective o
  rw [he]
  exact hp a

/-- Admit exact bit readings and retain the labels of the joint outcomes. -/
theorem admit_labelled_bits {Ω B : Type} [Fintype Ω] (h : Fintype.card Ω ≤ N)
    (coord : B → V) (bit : Ω → B → Bool)
    (hj : ∀ i, ∃ J : Joint Ω (n i), ∀ b, Reads J (F.X i (coord b)) (fun o => bit o b)) :
    ∃ W : BooleanWiring (D := F.catalog N r) coord,
      ∃ e : Ω ≃ ↥((F.catalog N r).fibre W.question), ∀ o, W.bit (e o) = bit o := by
  obtain ⟨W, e, he⟩ := F.toFamily.admit_labelled_bits N r h coord bit hj
  obtain ⟨W', e', he'⟩ := F.lift_wiring N r W
  exact ⟨W', e.trans e', fun o => (he' (e o)).trans (he o)⟩

/-- Every outcome of the admitted question has an originally specified bit pattern. -/
theorem admit_bits {Ω B : Type} [Fintype Ω] (h : Fintype.card Ω ≤ N)
    (coord : B → V) (bit : Ω → B → Bool)
    (hj : ∀ i, ∃ J : Joint Ω (n i), ∀ b, Reads J (F.X i (coord b)) (fun o => bit o b)) :
    ∃ W : BooleanWiring (D := F.catalog N r) coord, ∀ o, ∃ a : Ω, W.bit o = bit a := by
  obtain ⟨W, hw⟩ := F.toFamily.admit_bits N r h coord bit hj
  exact F.lift_wiring_property N r W (P := fun bits => ∃ a : Ω, bits = bit a) hw

/-- Admit the specified bit patterns when all their reading errors fit the soft tolerance. -/
theorem admit_soft_bits {Ω B : Type} [Fintype Ω] (h : Fintype.card Ω ≤ N)
    (coord : B → V) (bit : Ω → B → Bool)
    (hj : ∀ i, ∃ J : Joint Ω (n i), ∀ b o,
      sqNorm (F.X i (coord b) * J.Y o - (if bit o b then J.Y o else 0)) ≤ F.tol i) :
    ∃ W : BooleanWiring (D := F.catalog N r) coord, ∀ o, ∃ a : Ω, W.bit o = bit a := by
  let bad (v : V) (b : Bool) (o : Ω) : Prop :=
    ∃ j, v = coord j ∧ b = !(bit o j)
  have readBad (i : I) :
      ∃ J : Joint Ω (n i), ∀ v b o, bad v b o →
        sqNorm (F.X i v * J.Y o - (if b then 0 else J.Y o)) ≤ F.tol i := by
    obtain ⟨J, hJ⟩ := hj i
    refine ⟨J, ?_⟩
    intro v b o hb
    obtain ⟨j, rfl, rfl⟩ := hb
    cases hb : bit o j <;> simpa [hb] using hJ j o
  obtain ⟨c, e, he⟩ := F.admit_soft N r h bad readBad
  obtain ⟨W, e', he'⟩ := F.wiring_of_labels N r coord bit c e
    (fun o j => he (coord j) (!(bit o j)) o ⟨j, rfl, rfl⟩)
  refine ⟨W, fun o => ⟨e'.symm o, ?_⟩⟩
  simpa only [e'.apply_symm_apply] using he' (e'.symm o)

theorem pair_wire (hN : 4 ≤ N) (v w : V)
    (hc : ∀ i, Commute (F.X i v) (F.X i w)) :
    Nonempty (BooleanWiring (D := F.catalog N r) (pairCoords v w)) := by
  obtain ⟨W⟩ := F.toFamily.pair_wire N r hN v w hc
  obtain ⟨W', _, _⟩ := F.lift_wiring N r W
  exact ⟨W'⟩

theorem and_wire (hN : 4 ≤ N) (v w u : V)
    (hc : ∀ i, Commute (F.X i v) (F.X i w))
    (hmul : ∀ i, F.X i u = F.X i v * F.X i w) :
    ∃ W : BooleanWiring (D := F.catalog N r) (![v, w, u] : Fin 3 → V),
      ∀ o, W.bit o 2 = (W.bit o 0 && W.bit o 1) := by
  obtain ⟨W, hw⟩ := F.toFamily.and_wire N r hN v w u hc hmul
  exact F.lift_wiring_property N r W (P := fun bits => bits 2 = (bits 0 && bits 1)) hw

theorem parity_wire (hN : 4 ≤ N) (coord : Fin 3 → V) (b : Bool)
    (hc : ∀ i, Commute (F.X i (coord 0)) (F.X i (coord 1)))
    (hp : ∀ i,
      (2 * F.X i (coord 0) - 1) * (2 * F.X i (coord 1) - 1) * (2 * F.X i (coord 2) - 1) =
        signed b 1) :
    ∃ W : BooleanWiring (D := F.catalog N r) coord,
      ∀ o, ([0, 1, 2] : List (Fin 3)).foldr (fun j c => Bool.xor (!(W.bit o j)) c) false = b := by
  obtain ⟨W, hw⟩ := F.toFamily.parity_wire N r hN coord b hc hp
  exact F.lift_wiring_property N r W
    (P := fun bits => ([0, 1, 2] : List (Fin 3)).foldr
      (fun j c => Bool.xor (!(bits j)) c) false = b) hw

theorem magic_wire (hN : 4 ≤ N) (entry : Fin 3 → Fin 3 → V)
    (M : ∀ i, MagicSquare (Mat (n i)))
    (hs : ∀ i a b, (M i).entry a b = 2 * F.X i (entry a b) - 1) :
    Nonempty (MagicWiring (D := F.catalog N r) (entry 0 1) (entry 1 0)) := by
  obtain ⟨W⟩ := F.toFamily.magic_wire N r hN entry M hs
  have hr (a : Fin 3) := F.lift_wiring_property N r (W.rows a)
    (P := fun bits => ([0, 1, 2] : List (Fin 3)).foldr
      (fun j c => Bool.xor (!(bits j)) c) false = false) (W.rowParity a)
  have hc (a : Fin 3) := F.lift_wiring_property N r (W.cols a)
    (P := fun bits => ([0, 1, 2] : List (Fin 3)).foldr
      (fun j c => Bool.xor (!(bits j)) c) false = decide (a = 2)) (W.colParity a)
  choose rows hrows using hr
  choose cols hcols using hc
  exact ⟨⟨W.entry, W.xpos, W.zpos, rows, cols, hrows, hcols⟩⟩

theorem union_wire {T : Type} [Fintype T] [DecidableEq T]
    (hN : Fintype.card T + 1 ≤ N) (d : V) (x : T → V)
    (hs : ∀ i, F.X i d = ∑ t, F.X i (x t))
    (ho : ∀ i t u, t ≠ u → F.X i (x t) * F.X i (x u) = 0) :
    ∃ W : BooleanWiring (D := F.catalog N r) (fun b : Option T => b.elim d x),
      ∀ o, (∑ t, if W.bit o (some t) then (1 : ℕ) else 0) =
        if W.bit o none then 1 else 0 := by
  obtain ⟨W, hw⟩ := F.toFamily.union_wire N r hN d x hs ho
  exact F.lift_wiring_property N r W
    (P := fun bits => (∑ t, if bits (some t) then (1 : ℕ) else 0) =
      if bits none then 1 else 0) hw

theorem forces (hN : 1 ≤ N) (v : V) (b : Bool)
    (hb : ∀ i, F.X i v = if b then 1 else 0) :
    (F.catalog N r).Forces v b := by
  obtain ⟨c, hc⟩ := F.toFamily.forces N r hN v b hb
  obtain ⟨c', e, he⟩ := F.exact_question N r c
  refine ⟨c', fun o ho => ?_⟩
  let a := e.symm ⟨o, ho⟩
  simpa only [a, e.apply_symm_apply] using he v (!b) a (hc a.val a.property)

theorem indicators {k : ℕ} (hN : Fintype.card (Bits k) ≤ N)
    (x : Fin k → V) (Q : ∀ i, SignedContext (Mat (n i)) k)
    (hx : ∀ i j, F.X i (x j) = signProjection ((Q i).sign j)) :
    ∃ c : F.Question N, ∃ e : Bits k ≃ ↥((F.catalog N r).fibre c),
      (∀ s j, (F.catalog N r).inconsistent (x j) (s j) (e s).val) ∧
      (∀ (v : V) (s : Bits k), (∀ i, F.X i v = (Q i).outcome s) → ∀ t,
        (F.catalog N r).inconsistent v (!(decide (t = s))) (e t).val) := by
  obtain ⟨c, e, hs, hi⟩ := F.toFamily.indicators N r hN x Q hx
  obtain ⟨c', e', he'⟩ := F.exact_question N r c
  exact ⟨c', e.trans e', fun s j => he' _ _ (e s) (hs s j),
    fun v s h t => he' v _ (e t) (hi v s h t)⟩

end
end Networks.Dove.SoftFamily
