import Capacity.LayoutSearch
import Capacity.LayoutSpec
import Networks.GamePorts

/-! The port tables determine a finite numbering of game points and decide
the occurrence graph's raw relations at those indices. -/

noncomputable section

namespace Networks.GameAccess

open Capacity GameLoss
open Nat.Partrec (Code)

variable {d : ℕ} {κ : ℝ} {P : Code → PortData 16 d κ}

private abbrev Label := ℕ × ℕ

private def label {c : Code} (p : Point (P c)) : Label :=
  (p.1.val, p.2.val)

private theorem label_injective (c : Code) :
    Function.Injective (label (P := P) (c := c)) := by
  rintro ⟨x, i⟩ ⟨y, j⟩ h
  have hxy : x = y := Fin.ext (congrArg Prod.fst h)
  subst y
  have hij : i = j := Fin.ext (congrArg Prod.snd h)
  subst j
  rfl

private theorem flatMap_range_comp {X Y : Type*} [Primcodable X] [Primcodable Y]
    {n : X → ℕ} {f : X → ℕ → List Y} (hn : Computable n) (hf : Computable₂ f) :
    Computable (fun x => (List.range (n x)).flatMap (f x)) := by
  have step : Computable₂ (fun x : X => fun s : ℕ × List Y => s.2 ++ f x s.1) :=
    Computable₂.mk (Computable.list_append.comp (Computable.snd.comp Computable.snd)
      (hf.comp Computable.fst (Computable.fst.comp Computable.snd)))
  refine (Computable.nat_rec hn (Computable.const []) step).of_eq fun x => ?_
  induction n x with
  | zero => rfl
  | succ k ih =>
    change (Nat.rec [] (fun y ih => ih ++ f x y) k) ++ f x k = _
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih]

variable (ports : PortAccess P)

private def fibreLabels (c : Code) (x : ℕ) : List Label :=
  (List.range (ports.copies (c, x))).map fun u => (x, u)

private def labels (c : Code) : List Label :=
  (List.range (P c).questions).flatMap (fibreLabels ports c)

private theorem labels_comp : Computable (labels ports) := by
  apply flatMap_range_comp ports.questions_comp
  apply Computable₂.mk
  have hRange : Computable (fun t : Code × ℕ => List.range (ports.copies t)) :=
    Primrec.list_range.to_comp.comp ports.copies_comp
  have hMap : Primrec (fun t : ℕ × List ℕ => t.2.map fun u => (t.1, u)) :=
    Primrec.list_map Primrec.snd (Primrec₂.mk
      ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))
  exact hMap.to_comp.comp (Computable.snd.pair hRange)

private theorem mem_fibreLabels {c : Code} {x : ℕ} {v : Label} :
    v ∈ fibreLabels ports c x ↔ v.1 = x ∧ v.2 < ports.copies (c, x) := by
  rcases v with ⟨y, u⟩
  simp [fibreLabels, Prod.mk.injEq, eq_comm, and_comm]

private theorem mem_labels {c : Code} {v : Label} :
    v ∈ labels ports c ↔ v.1 < (P c).questions ∧ v.2 < ports.copies (c, v.1) := by
  simp only [labels, List.mem_flatMap, List.mem_range, mem_fibreLabels]
  constructor
  · rintro ⟨x, hx, rfl, hu⟩
    exact ⟨hx, hu⟩
  · rintro ⟨hx, hu⟩
    exact ⟨v.1, hx, rfl, hu⟩

private theorem labels_nodup (c : Code) : (labels ports c).Nodup := by
  rw [labels, List.nodup_flatMap]
  refine ⟨fun x _ => ?_, List.nodup_range.imp ?_⟩
  · exact (List.nodup_map_iff (fun _ _ h => congrArg Prod.snd h)).mpr List.nodup_range
  · intro x y hxy v hv hw
    exact hxy (((mem_fibreLabels ports).mp hv).1.symm.trans ((mem_fibreLabels ports).mp hw).1)

private def labelEquiv (c : Code) : Point (P c) ≃ {v // v ∈ labels ports c} :=
  Equiv.ofBijective
    (fun p => ⟨label p, (mem_labels ports).mpr ⟨p.1.isLt,
      (ports.copies_eq c p.1).symm ▸ p.2.isLt⟩⟩)
    ⟨fun _ _ h => label_injective c (congrArg Subtype.val h), by
      rintro ⟨⟨x, u⟩, hv⟩
      obtain ⟨hx, hu⟩ := (mem_labels ports).mp hv
      let q : (P c).X := ⟨x, hx⟩
      have hu' : u < (P c).copies q := (ports.copies_eq c q) ▸ hu
      exact ⟨⟨q, ⟨u, hu'⟩⟩, rfl⟩⟩

private def listIndex (c : Code) : Fin (labels ports c).length ≃ {v // v ∈ labels ports c} :=
  Equiv.ofBijective (fun i => ⟨(labels ports c).get i, List.get_mem _ _⟩)
    ⟨fun _ _ h => (labels_nodup ports c).get_inj_iff.mp (congrArg Subtype.val h), by
      rintro ⟨v, hv⟩
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp hv
      exact ⟨i, Subtype.ext hi⟩⟩

private def rawIndex (c : Code) : Point (P c) ≃ Fin (labels ports c).length :=
  (labelEquiv ports c).trans (listIndex ports c).symm

private theorem labels_length (c : Code) :
    (labels ports c).length = Fintype.card (Point (P c)) := by
  simpa only [Fintype.card_fin] using (Fintype.card_congr (rawIndex ports c)).symm

private def index (c : Code) : Point (P c) ≃ Fin (Fintype.card (Point (P c))) :=
  (rawIndex ports c).trans (finCongr (labels_length ports c))

private def decode (r : Code × ℕ) : Label :=
  LayoutSearch.get (labels ports r.1) r.2 (0, 0)

private theorem decode_comp : Computable (decode ports) :=
  (LayoutSearch.get_comp (0, 0)).comp ((labels_comp ports).comp Computable.fst) Computable.snd

private theorem decode_eq (c : Code) (p : Point (P c)) :
    decode ports (c, (index ports c p).val) = label p := by
  change ((labels ports c)[(rawIndex ports c p).val]?).getD (0, 0) = label p
  rw [List.getElem?_eq_getElem (rawIndex ports c p).isLt, Option.getD_some]
  have h : listIndex ports c (rawIndex ports c p) = labelEquiv ports c p := by
    simp only [rawIndex, Equiv.trans_apply, Equiv.apply_symm_apply]
  exact congrArg Subtype.val h

private def anyBelow {X : Type*} (test : X → ℕ → Bool) (x : X) (n : ℕ) : Bool :=
  !(LayoutSearch.all (fun r i => !(test r i)) x n)

private theorem anyBelow_comp {X : Type*} [Primcodable X] {test : X → ℕ → Bool}
    (ht : Computable₂ test) : Computable₂ (anyBelow test) :=
  Computable₂.mk (Primrec.not.to_comp.comp
    (LayoutSearch.all_comp (Computable₂.mk (Primrec.not.to_comp.comp ht))))

private theorem not_true_iff (b : Bool) : (!b) = true ↔ ¬ b = true := by
  cases b <;> simp

private theorem anyBelow_true {X : Type*} (test : X → ℕ → Bool) (x : X) (n : ℕ) :
    anyBelow test x n = true ↔ ∃ i : Fin n, test x i.val = true := by
  classical
  simp only [anyBelow, not_true_iff, LayoutSearch.all_eq, not_forall, not_not, exists_prop]
  exact ⟨fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩, fun ⟨i, h⟩ => ⟨i.val, i.isLt, h⟩⟩

private abbrev Query := Code × Label × Label
private abbrev AnswerQuery := Code × Label × Label × ℕ × ℕ

private def portMatches (side : Bool) (r : Code × Label) (t : ℕ) : Bool :=
  decide (ports.port (r.1, t, side) = r.2)

private theorem portMatches_comp (side : Bool) : Computable₂ (portMatches ports side) :=
  Computable₂.mk (Primrec.eq.decide.to_comp.comp
    (ports.port_comp.comp ((Computable.fst.comp Computable.fst).pair
      (Computable.snd.pair (Computable.const side))))
    (Computable.snd.comp Computable.fst))

private theorem portMatches_true (c : Code) (t : (P c).T) (side : Bool) (p : Point (P c)) :
    portMatches ports side (c, label p) t.val = true ↔ (P c).game.port (t, side) = p := by
  simp only [portMatches, ports.port_eq, decide_eq_true_eq]
  exact (label_injective (P := P) c).eq_iff

private def testMatches (r : Query) (t : ℕ) : Bool :=
  portMatches ports false (r.1, r.2.1) t && portMatches ports true (r.1, r.2.2) t

private theorem testMatches_comp : Computable₂ (testMatches ports) := by
  have hr : Computable (Prod.fst : Query × ℕ → Query) := Computable.fst
  have hc := Computable.fst.comp hr
  have hpair := Computable.snd.comp hr
  exact Computable₂.mk (Primrec.and.to_comp.comp
    ((portMatches_comp ports false).comp (hc.pair (Computable.fst.comp hpair)) Computable.snd)
    ((portMatches_comp ports true).comp (hc.pair (Computable.snd.comp hpair)) Computable.snd))

private theorem testMatches_true (c : Code) (t : (P c).T) (p q : Point (P c)) :
    testMatches ports (c, label p, label q) t.val = true ↔
      (P c).game.port (t, false) = p ∧ (P c).game.port (t, true) = q := by
  simp only [testMatches, Bool.and_eq_true, portMatches_true]

private def moveMatches (r : Query) (g : ℕ) : Bool :=
  decide ((r.2.1.1, ports.step (r.1, g, r.2.1.1, r.2.1.2)) = r.2.2)

private theorem moveMatches_comp : Computable₂ (moveMatches ports) := by
  have hr : Computable (Prod.fst : Query × ℕ → Query) := Computable.fst
  have hpair := Computable.snd.comp hr
  have hp := Computable.fst.comp hpair
  have hx := Computable.fst.comp hp
  have hm := ports.step_comp.comp ((Computable.fst.comp hr).pair (Computable.snd.pair hp))
  exact Computable₂.mk (Primrec.eq.decide.to_comp.comp (hx.pair hm) (Computable.snd.comp hpair))

private theorem moveMatches_true (c : Code) (g : Fin d) (p q : Point (P c)) :
    moveMatches ports (c, label p, label q) g.val = true ↔ GameLoss.move (P c) g p = q := by
  change decide ((p.1.val, ports.step (c, g.val, p.1.val, p.2.val)) = label q) = true ↔ _
  rw [ports.step_eq, decide_eq_true_eq]
  change label (P := P) (c := c) (GameLoss.move (P c) g p) = label q ↔ _
  exact (label_injective (P := P) c).eq_iff

private def losingTest (r : AnswerQuery) (t : ℕ) : Bool :=
  testMatches ports (r.1, r.2.1, r.2.2.1) t && ports.losing (r.1, t, r.2.2.2)

private theorem losingTest_comp : Computable₂ (losingTest ports) := by
  have hr : Computable (Prod.fst : AnswerQuery × ℕ → AnswerQuery) := Computable.fst
  have hc := Computable.fst.comp hr
  have hp := Computable.snd.comp hr
  have htail := Computable.snd.comp hp
  have hQuery := hc.pair ((Computable.fst.comp hp).pair (Computable.fst.comp htail))
  exact Computable₂.mk (Primrec.and.to_comp.comp
    ((testMatches_comp ports).comp hQuery Computable.snd)
    (ports.losing_comp.comp (hc.pair (Computable.snd.pair (Computable.snd.comp htail)))))

private theorem losingTest_true (c : Code) (t : (P c).T) (p q : Point (P c)) (a b : Fin 16) :
    losingTest ports (c, label p, label q, a.val, b.val) t.val = true ↔
      (P c).game.port (t, false) = p ∧ (P c).game.port (t, true) = q ∧
        (a, b) ∈ (P c).game.losing t := by
  simp only [losingTest, Bool.and_eq_true, testMatches_true, ports.losing_eq, decide_eq_true_eq,
    and_assoc]

private def leftLabel (r : Code × Label) : Bool :=
  anyBelow (portMatches ports false) r (P r.1).tests

private theorem leftLabel_comp : Computable (leftLabel ports) :=
  (anyBelow_comp (portMatches_comp ports false)).comp Computable.id
    (ports.tests_comp.comp Computable.fst)

private def adjLabel (r : Query) : Bool :=
  !decide (r.2.1 = r.2.2) &&
    (anyBelow (testMatches ports) r (P r.1).tests || anyBelow (moveMatches ports) r d)

private theorem adjLabel_comp : Computable (adjLabel ports) := by
  have hp : Computable (Prod.snd : Query → Label × Label) := Computable.snd
  exact Primrec.and.to_comp.comp
    (Primrec.not.to_comp.comp (Primrec.eq.decide.to_comp.comp
      (Computable.fst.comp hp) (Computable.snd.comp hp)))
    (Primrec.or.to_comp.comp
      ((anyBelow_comp (testMatches_comp ports)).comp Computable.id
        (ports.tests_comp.comp Computable.fst))
      ((anyBelow_comp (moveMatches_comp ports)).comp Computable.id (Computable.const d)))

private def badLabel (r : AnswerQuery) : Bool :=
  anyBelow (losingTest ports) r (P r.1).tests ||
    (anyBelow (moveMatches ports) (r.1, r.2.1, r.2.2.1) d &&
      !decide (r.2.2.2.1 = r.2.2.2.2))

private theorem badLabel_comp : Computable (badLabel ports) := by
  have hp : Computable (Prod.snd : AnswerQuery → Label × Label × ℕ × ℕ) := Computable.snd
  have htail := Computable.snd.comp hp
  have ha := Computable.snd.comp htail
  have hQuery := Computable.fst.pair ((Computable.fst.comp hp).pair (Computable.fst.comp htail))
  exact Primrec.or.to_comp.comp
    ((anyBelow_comp (losingTest_comp ports)).comp Computable.id
      (ports.tests_comp.comp Computable.fst))
    (Primrec.and.to_comp.comp
      ((anyBelow_comp (moveMatches_comp ports)).comp hQuery (Computable.const d))
      (Primrec.not.to_comp.comp (Primrec.eq.decide.to_comp.comp
        (Computable.fst.comp ha) (Computable.snd.comp ha))))

/-- Effective access to the occurrence graph of a family of port games.
Each operation is total, with its graph interpretation asserted at valid indices. -/
structure Access (P : Code → PortData 16 d κ) where
  index : ∀ c, Point (P c) ≃ Fin (Fintype.card (Point (P c)))
  size_comp : Computable (fun c => Fintype.card (Point (P c)))
  decode : Code × ℕ → ℕ × ℕ
  decode_comp : Computable decode
  decode_eq : ∀ c (p : Point (P c)), decode (c, (index c p).val) = (p.1.val, p.2.val)
  adj : Code × ℕ × ℕ → Bool
  bad : Code × ℕ × ℕ × ℕ × ℕ → Bool
  left : Code × ℕ → Bool
  adj_comp : Computable adj
  bad_comp : Computable bad
  left_comp : Computable left
  adj_eq : ∀ c (p q : Point (P c)),
    adj (c, (index c p).val, (index c q).val) = true ↔ GamePorts.RawAdj (P c) p q
  bad_eq : ∀ c (p q : Point (P c)) (a b : Fin 16),
    bad (c, (index c p).val, (index c q).val, a.val, b.val) = true ↔ GamePorts.RawBad (P c) p q a b
  left_eq : ∀ c (p : Point (P c)),
    left (c, (index c p).val) = true ↔ GamePorts.IsLeft (P c) p

/-- Compute the point count, labels and graph relations from the port tables. -/
def ofPortAccess : Access P where
  index := index ports
  size_comp := (Computable.list_length.comp (labels_comp ports)).of_eq (labels_length ports)
  decode := decode ports
  decode_comp := decode_comp ports
  decode_eq := decode_eq ports
  adj r := adjLabel ports (r.1, decode ports (r.1, r.2.1), decode ports (r.1, r.2.2))
  bad r := badLabel ports
    (r.1, decode ports (r.1, r.2.1), decode ports (r.1, r.2.2.1), r.2.2.2)
  left r := leftLabel ports (r.1, decode ports r)
  adj_comp := by
    have hr : Computable (Prod.snd : Code × ℕ × ℕ → ℕ × ℕ) := Computable.snd
    exact (adjLabel_comp ports).comp (Computable.fst.pair
      (((decode_comp ports).comp (Computable.fst.pair (Computable.fst.comp hr))).pair
        ((decode_comp ports).comp (Computable.fst.pair (Computable.snd.comp hr)))))
  bad_comp := by
    have hr : Computable (Prod.snd : Code × ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ) := Computable.snd
    have htail := Computable.snd.comp hr
    exact (badLabel_comp ports).comp (Computable.fst.pair
      (((decode_comp ports).comp (Computable.fst.pair (Computable.fst.comp hr))).pair
        (((decode_comp ports).comp (Computable.fst.pair (Computable.fst.comp htail))).pair
          (Computable.snd.comp htail))))
  left_comp := (leftLabel_comp ports).comp (Computable.fst.pair (decode_comp ports))
  adj_eq c p q := by
    simp only [decode_eq, adjLabel, Bool.and_eq_true, Bool.or_eq_true, not_true_iff,
      decide_eq_true_eq, (label_injective (P := P) c).eq_iff, anyBelow_true,
      testMatches_true, moveMatches_true, GamePorts.RawAdj]
  bad_eq c p q a b := by
    simp only [decode_eq, badLabel, Bool.and_eq_true, Bool.or_eq_true, not_true_iff,
      decide_eq_true_eq, anyBelow_true, losingTest_true, moveMatches_true, Fin.val_inj,
      GamePorts.RawBad]
  left_eq c p := by
    simp only [decode_eq, leftLabel, anyBelow_true, portMatches_true, GamePorts.IsLeft]

end Networks.GameAccess
