import Networks.EnumSyntaxArith
import Networks.EnumSyntaxCodec

/-!
The finite validation predicate on the serialized tables. Every quantifier ranges
over an input-specified finite interval. The test only uses rational arithmetic.
-/

noncomputable section
namespace Networks.Enum.Table

open Capacity

def rawMean (d : Net) (r : Table) (a i t : ℕ) : ℚ :=
  ∑ j : Fin d.1, (coeff d i j.val).val * (r.sent a j.val t).val

def rawSep (d : Net) (r : Table) (a b i t : ℕ) : Prop :=
  rawMean d r a i t + (r.hi a i t).val ≤ rawMean d r b i t + (r.lo b i t).val ∨
    rawMean d r b i t + (r.hi b i t).val ≤ rawMean d r a i t + (r.lo a i t).val

def rawEnergy (r : Table) (a i : ℕ) : ℚ :=
  ∑ t : Fin r.n, (r.sent a i t.val).val ^ 2

def Rules (d : Net) (r : Table) : Prop :=
  0 < r.m ∧
  (allFin r.N fun a => r.msg a < r.m) ∧
  (allFin r.N fun a => allFin d.1 fun i => rawEnergy r a i ≤ (r.n : ℚ)) ∧
  (allFin r.N fun a => allFin r.N fun b => r.msg a = r.msg b →
    allFin r.n fun t => (r.sent a d.2.1 t).val = (r.sent b d.2.1 t).val) ∧
  (allFin r.N fun a => allFin r.N fun b => a ≠ b → r.msg a = r.msg b →
    exFin d.1 fun i => exFin r.n fun t =>
      (r.hi a i t).val ≤ (r.lo b i t).val ∨ (r.hi b i t).val ≤ (r.lo a i t).val) ∧
  (allFin r.N fun a => allFin r.N fun b => allFin d.1 fun i => i ≠ d.2.1 →
    allFin r.n fun t => (r.sent a i t).val ≠ (r.sent b i t).val →
      exFin r.n fun s => s < t ∧ rawSep d r a b i s) ∧
  (allFin r.N fun a => allFin r.N fun b => r.msg a ≠ r.msg b →
    exFin r.n fun t => rawSep d r a b d.2.1 t)

variable {α : Type} [Primcodable α] {d : α → Net} {r : α → Table} {a b i t : α → ℕ}

private theorem sent_val_prim (hr : Primrec r) (ha : Primrec a) (hi : Primrec i)
    (ht : Primrec t) : RatPrim (fun x => ((r x).sent (a x) (i x) (t x)).val) :=
  ⟨_, sent_prim.comp (hr.pair (ha.pair (hi.pair ht))), fun _ => rfl⟩

private theorem lo_val_prim (hr : Primrec r) (ha : Primrec a) (hi : Primrec i)
    (ht : Primrec t) : RatPrim (fun x => ((r x).lo (a x) (i x) (t x)).val) :=
  ⟨_, lo_prim.comp (hr.pair (ha.pair (hi.pair ht))), fun _ => rfl⟩

private theorem hi_val_prim (hr : Primrec r) (ha : Primrec a) (hi : Primrec i)
    (ht : Primrec t) : RatPrim (fun x => ((r x).hi (a x) (i x) (t x)).val) :=
  ⟨_, hi_prim.comp (hr.pair (ha.pair (hi.pair ht))), fun _ => rfl⟩

private theorem rawMean_prim (hd : Primrec d) (hr : Primrec r)
    (ha : Primrec a) (hi : Primrec i) (ht : Primrec t) :
    RatPrim (fun x => rawMean (d x) (r x) (a x) (i x) (t x)) := by
  refine RatPrim.sum (v := fun x j =>
    (coeff (d x) (i x) j).val * ((r x).sent (a x) j (t x)).val) (Primrec.fst.comp hd) ?_
  exact (RatPrim.val (coeff_prim.comp
    ((hd.comp Primrec.fst).pair ((hi.comp Primrec.fst).pair Primrec.snd)))).mul
      (sent_val_prim (hr.comp Primrec.fst) (ha.comp Primrec.fst) Primrec.snd
        (ht.comp Primrec.fst))

private theorem rawSep_prim (hd : Primrec d) (hr : Primrec r)
    (ha : Primrec a) (hb : Primrec b) (hi : Primrec i) (ht : Primrec t) :
    PrimrecPred (fun x => rawSep (d x) (r x) (a x) (b x) (i x) (t x)) := by
  have ua := rawMean_prim hd hr ha hi ht
  have ub := rawMean_prim hd hr hb hi ht
  exact ((ua.add (hi_val_prim hr ha hi ht)).le (ub.add (lo_val_prim hr hb hi ht))).or
    ((ub.add (hi_val_prim hr hb hi ht)).le (ua.add (lo_val_prim hr ha hi ht)))

private theorem rawEnergy_prim (hr : Primrec r) (ha : Primrec a) (hi : Primrec i) :
    RatPrim (fun x => rawEnergy (r x) (a x) (i x)) := by
  refine RatPrim.sum (v := fun x t => ((r x).sent (a x) (i x) t).val ^ 2)
    (n_prim.comp hr) ?_
  exact (sent_val_prim (hr.comp Primrec.fst) (ha.comp Primrec.fst) (hi.comp Primrec.fst)
    Primrec.snd).sq

private theorem neq_nat_prim (ha : Primrec a) (hb : Primrec b) :
    PrimrecPred (fun x => a x ≠ b x) := (Primrec.eq.comp ha hb).not

private theorem neq_rat_prim {f g : α → ℚ} (hf : RatPrim f) (hg : RatPrim g) :
    PrimrecPred (fun x => f x ≠ g x) := (hf.eq hg).not

private theorem eq_nat_prim (ha : Primrec a) (hb : Primrec b) :
    PrimrecPred (fun x => a x = b x) := Primrec.eq.comp ha hb

private theorem lt_nat_prim (ha : Primrec a) (hb : Primrec b) :
    PrimrecPred (fun x => a x < b x) := Primrec.nat_lt.comp ha hb

private theorem msg_read_prim (hr : Primrec r) (ha : Primrec a) :
    Primrec (fun x => (r x).msg (a x)) := msg_prim.comp hr ha

private theorem fst_prim {β γ : Type} [Primcodable β] [Primcodable γ]
    {f : α → β × γ} (hf : Primrec f) : Primrec (fun x => (f x).1) := Primrec.fst.comp hf

private theorem snd_prim {β γ : Type} [Primcodable β] [Primcodable γ]
    {f : α → β × γ} (hf : Primrec f) : Primrec (fun x => (f x).2) := Primrec.snd.comp hf

private theorem m_read_prim (hr : Primrec r) : Primrec (fun x => (r x).m) := m_prim.comp hr
private theorem n_read_prim (hr : Primrec r) : Primrec (fun x => (r x).n) := n_prim.comp hr
private theorem N_read_prim (hr : Primrec r) : Primrec (fun x => (r x).N) := N_prim.comp hr

set_option maxHeartbeats 1500000 in
theorem rules_prim : PrimrecRel Rules := by
  change PrimrecPred (fun x : Net × Table => Rules x.1 x.2)
  unfold Rules
  with_reducible_and_instances repeat' first
    | exact Primrec.fst
    | exact Primrec.snd
    | exact Primrec.const 0
    | apply PrimrecPred.and
    | apply PrimrecPred.or
    | apply allFin_prim
    | apply exFin_prim
    | apply rawSep_prim
    | apply lt_nat_prim
    | apply neq_nat_prim
    | apply eq_nat_prim
    | apply neq_rat_prim
    | apply imp_prim
    | apply RatPrim.le
    | apply RatPrim.eq
    | apply RatPrim.nat
    | apply rawEnergy_prim
    | apply sent_val_prim
    | apply lo_val_prim
    | apply hi_val_prim
    | apply msg_read_prim
    | apply m_read_prim
    | apply n_read_prim
    | apply N_read_prim
    | apply fst_prim
    | apply snd_prim

open scoped Classical in
def test (d : Net) (r : Table) : Bool := decide (Rules d r)

theorem test_prim : Primrec₂ test := by
  classical
  exact rules_prim.decide

theorem test_comp : Computable₂ test := test_prim.to_comp

theorem test_iff_rules (d : Net) (r : Table) : test d r = true ↔ Rules d r := by
  classical
  exact decide_eq_true_iff

end Networks.Enum.Table
