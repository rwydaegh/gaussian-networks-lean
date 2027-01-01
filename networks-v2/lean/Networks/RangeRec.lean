import Mathlib.Computability.RE

/-! Closure of c.e. predicates and computable selection from total c.e. relations. -/

namespace Networks.Range

open Nat.Partrec (Code)
variable {α β : Type*}

private def semidec (P : α → Prop) (x : α) : Part Unit :=
  Part.assert (P x) fun _ => Part.some ()

@[simp] private theorem semidec_dom (P : α → Prop) (x : α) :
    (semidec P x).Dom ↔ P x := by
  simp [semidec, Part.dom_iff_mem]

variable [Primcodable α] [Primcodable β]

/-- The preimage of a c.e. predicate under a computable function is c.e. -/
theorem re_comp {f : α → β} {P : β → Prop} (hP : REPred P) (hf : Computable f) :
    REPred (fun x => P (f x)) :=
  (show Partrec (semidec P) from hP).comp hf

/-- A predicate with a computable Boolean decision function is c.e. -/
theorem re_of_computable {P : α → Prop} [DecidablePred P]
    (hP : Computable (fun x => decide (P x))) : REPred P :=
  hP.computablePred.to_re

/-- Run both semidecision procedures in sequence. -/
theorem re_and {P Q : α → Prop} (hP : REPred P) (hQ : REPred Q) :
    REPred (fun x => P x ∧ Q x) := by
  have p : Partrec (semidec P) := hP
  have q : Partrec (semidec Q) := hQ
  have h : Partrec (fun x => (semidec P x).bind (fun _ => semidec Q x)) :=
    p.bind (q.comp (Computable.fst : Computable (@Prod.fst α Unit))).to₂
  exact h.dom_re.of_eq (fun x => by simp [Part.bind_dom])

/-- Dovetail two semidecision procedures and accept upon the first success. -/
theorem re_or {P Q : α → Prop} (hP : REPred P) (hQ : REPred Q) :
    REPred (fun x => P x ∨ Q x) := by
  obtain ⟨f, hf, he⟩ := Partrec.merge' (show Partrec (semidec P) from hP)
    (show Partrec (semidec Q) from hQ)
  exact hf.dom_re.of_eq (fun x => by simpa only [semidec_dom] using (he x).2)

private def accepts (c : Code) (x : α) (s : ℕ) : Bool :=
  (c.evaln s (Encodable.encode x)).isSome

private theorem accepts_comp (c : Code) : Computable₂ (accepts (α := α) c) :=
  Primrec.option_isSome.to_comp.comp (Code.primrec_evaln.to_comp.comp
    ((Computable.snd.pair (Computable.const c)).pair (Computable.encode.comp Computable.fst)))

private theorem exists_accepts {P : α → Prop} (hP : REPred P) :
    ∃ c : Code, ∀ x, P x ↔ ∃ s, accepts c x s := by
  have h : Nat.Partrec (fun n => (Encodable.decode (α := α) n : Part α).bind
      (fun x => (semidec P x).map Encodable.encode)) := hP
  obtain ⟨c, hc⟩ := Code.exists_code.mp h
  refine ⟨c, fun x => ?_⟩
  have he : (c.eval (Encodable.encode x)).Dom ↔ P x := by
    rw [hc]
    simp [Part.dom_iff_mem, semidec, Encodable.encodek]
  rw [← he]
  simp only [Part.dom_iff_mem, Code.evaln_complete, accepts, Option.isSome_iff_exists]
  exact exists_comm

/-- Decode the proposed witness and simulate the semidecision procedure for the proposed time. -/
private def trial (c : Code) (x : α) (n : ℕ) : Option β :=
  (Encodable.decode n.unpair.1).bind (fun y =>
    cond (accepts c (x, y) n.unpair.2) (some y) none)

private theorem trial_comp (c : Code) : Computable₂ (trial (α := α) (β := β) c) := by
  have hu : Computable (fun p : α × ℕ => p.2.unpair) :=
    Computable.unpair.comp Computable.snd
  have hd : Computable (fun p : α × ℕ => Encodable.decode (α := β) p.2.unpair.1) :=
    Computable.decode.comp (Computable.fst.comp hu)
  have ht : Computable (fun p : (α × ℕ) × β => accepts c (p.1.1, p.2) p.1.2.unpair.2) :=
    (accepts_comp c).comp ((Computable.fst.comp Computable.fst).pair Computable.snd)
      ((Computable.snd.comp hu).comp Computable.fst)
  exact Computable.option_bind hd (Computable.cond ht
    (Computable.option_some.comp Computable.snd) (Computable.const none)).to₂

private theorem mem_trial {c : Code} {x : α} {n : ℕ} {y : β} :
    y ∈ trial c x n ↔ Encodable.decode n.unpair.1 = some y ∧ accepts c (x, y) n.unpair.2 := by
  cases hd : Encodable.decode (α := β) n.unpair.1 with
  | none => simp [trial, hd, Option.mem_def]
  | some z =>
    by_cases h : z = y
    · subst y
      cases hz : accepts c (x, z) n.unpair.2 <;> simp [trial, hd, hz, Option.mem_def]
    · cases hz : accepts c (x, z) n.unpair.2 <;> simp [trial, hd, hz, h, Option.mem_def]

private theorem partial_choice {R : α → β → Prop}
    (hR : REPred (fun p : α × β => R p.1 p.2)) :
    ∃ f : α → Part β, Partrec f ∧
      (∀ x y, y ∈ f x → R x y) ∧ (∀ x, (f x).Dom ↔ ∃ y, R x y) := by
  obtain ⟨c, hc⟩ := exists_accepts hR
  refine ⟨fun x => Nat.rfindOpt (trial c x), Partrec.rfindOpt (trial_comp c), ?_, ?_⟩
  · intro x y hy
    obtain ⟨n, hn⟩ := Nat.rfindOpt_spec hy
    exact (hc (x, y)).mpr ⟨n.unpair.2, (mem_trial.mp hn).2⟩
  · intro x
    rw [Nat.rfindOpt_dom]
    constructor
    · rintro ⟨n, y, hn⟩
      exact ⟨y, (hc (x, y)).mpr ⟨n.unpair.2, (mem_trial.mp hn).2⟩⟩
    · rintro ⟨y, hy⟩
      obtain ⟨s, hs⟩ := (hc (x, y)).mp hy
      exact ⟨Nat.pair (Encodable.encode y) s, y, mem_trial.mpr (by
        simp [Nat.unpair_pair, Encodable.encodek, hs])⟩

/-- Existential projection of a c.e. relation is c.e. -/
theorem re_exists {R : α → β → Prop} (hR : REPred (fun p : α × β => R p.1 p.2)) :
    REPred (fun x => ∃ y, R x y) := by
  obtain ⟨f, hf, _, hdom⟩ := partial_choice hR
  exact hf.dom_re.of_eq hdom

/-- A total c.e. relation on primitive-recursively coded types has a computable selector. -/
theorem re_choice {R : α → β → Prop} (hR : REPred (fun p : α × β => R p.1 p.2))
    (hTotal : ∀ x, ∃ y, R x y) : ∃ f : α → β, Computable f ∧ ∀ x, R x (f x) := by
  obtain ⟨f, hf, hvalid, hdom⟩ := partial_choice hR
  let hd (x : α) : (f x).Dom := (hdom x).mpr (hTotal x)
  exact ⟨fun x => (f x).get (hd x), hf.of_eq_tot (fun x => Part.get_mem (hd x)),
    fun x => hvalid x _ (Part.get_mem (hd x))⟩

end Networks.Range

#print axioms Networks.Range.re_comp
#print axioms Networks.Range.re_of_computable
#print axioms Networks.Range.re_and
#print axioms Networks.Range.re_or
#print axioms Networks.Range.re_exists
#print axioms Networks.Range.re_choice
