import Networks.GapAugEncodeAccess
import Networks.GapAugEncodeReindex
import Networks.GapAugModel

/-! Exact serialization of the selected augmented scalar networks. -/

namespace Networks.GapAugEncode

open Capacity GapCore
open Gap (AugNode)

private abbrev K (r n slots : ℕ) := r * n * slots * 2

/-- Count relays in the two banks, six main stages, and padding paths. -/
def relayCount (r n slots m p : ℕ) := m + (K r n slots * 6 + (m + p))

def relayIndex (r n slots m p : ℕ) :
    AugNode m p (Users (Fin r × Fin n) (Fin slots)) ≃ Fin (relayCount r n slots m p) :=
  let keys : Gap.Node (Users (Fin r × Fin n) (Fin slots)) ≃ Fin (K r n slots * 6) :=
    Gap.nodeEquiv.trans ((Equiv.prodComm _ _).trans
      ((Equiv.prodCongr (userIndex r n slots) (Equiv.refl _)).trans finProdFinEquiv))
  let main : Gap.Node (Users (Fin r × Fin n) (Fin slots)) ⊕ Fin m ⊕ Fin p ≃
      Fin (K r n slots * 6 + (m + p)) :=
    (Equiv.sumCongr keys finSumFinEquiv).trans finSumFinEquiv
  let nodes : AugNode m p (Users (Fin r × Fin n) (Fin slots)) ≃
      Fin m ⊕ Gap.Node (Users (Fin r × Fin n) (Fin slots)) ⊕ Fin m ⊕ Fin p :=
    { toFun := fun
        | .first a => .inl a
        | .main v => .inr (.inl v)
        | .last a => .inr (.inr (.inl a))
        | .pad a => .inr (.inr (.inr a))
      invFun := fun
        | .inl a => .first a
        | .inr (.inl v) => .main v
        | .inr (.inr (.inl a)) => .last a
        | .inr (.inr (.inr a)) => .pad a
      left_inv := fun v => by cases v <;> rfl
      right_inv := fun v => by rcases v with a | v | a | a <;> rfl }
  nodes.trans ((Equiv.sumCongr (Equiv.refl _) main).trans finSumFinEquiv)

private def stage {ι : Type} (v : Gap.Node ι) : ℕ := (Gap.nodeEquiv v).1.val

private theorem index_first {r n slots m p : ℕ} (a : Fin m) :
    (relayIndex r n slots m p (.first a)).val = a.val := rfl

private theorem index_main {r n slots m p : ℕ}
    (v : Gap.Node (Users (Fin r × Fin n) (Fin slots))) :
    (relayIndex r n slots m p (.main v)).val =
      m + (stage v + 6 * (userIndex r n slots (Gap.nodeEquiv v).2).val) := rfl

private theorem index_last {r n slots m p : ℕ} (a : Fin m) :
    (relayIndex r n slots m p (.last a)).val = m + (K r n slots * 6 + a.val) := rfl

private theorem index_pad {r n slots m p : ℕ} (a : Fin p) :
    (relayIndex r n slots m p (.pad a)).val = m + (K r n slots * 6 + (m + a.val)) := rfl

private def tag (m k i : ℕ) : ℕ :=
  if i < m then 6 else
    if i - m < k * 6 then (i - m) % 6 else
      if i - m < k * 6 + m then 7 else 8

private def userAt (m i : ℕ) : ℕ := (i - m) / 6

@[simp] private theorem tag_first {r n slots m p : ℕ} (a : Fin m) :
    tag m (K r n slots) (relayIndex r n slots m p (.first a)) = 6 := by
  simp [tag, index_first, a.isLt]

@[simp] private theorem tag_main {r n slots m p : ℕ}
    (v : Gap.Node (Users (Fin r × Fin n) (Fin slots))) :
    tag m (K r n slots) (relayIndex r n slots m p (.main v)) = stage v := by
  have hs : stage v < 6 := (Gap.nodeEquiv v).1.isLt
  have hu : (userIndex r n slots (Gap.nodeEquiv v).2).val < K r n slots :=
    (userIndex r n slots (Gap.nodeEquiv v).2).isLt
  rw [index_main]
  have hi : ¬ m + (stage v + 6 * (userIndex r n slots (Gap.nodeEquiv v).2).val) < m :=
    Nat.not_lt_of_ge (Nat.le_add_right _ _)
  have ht : stage v + 6 * (userIndex r n slots (Gap.nodeEquiv v).2).val <
      K r n slots * 6 := by unfold K at *; omega
  simp [tag, hi, ht, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]

@[simp] private theorem tag_last {r n slots m p : ℕ} (a : Fin m) :
    tag m (K r n slots) (relayIndex r n slots m p (.last a)) = 7 := by
  have ha := a.isLt
  rw [index_last]
  simp only [tag, Nat.not_lt_of_ge (Nat.le_add_right _ _), ↓reduceIte, Nat.add_sub_cancel_left]
  split <;> omega

@[simp] private theorem tag_pad {r n slots m p : ℕ} (a : Fin p) :
    tag m (K r n slots) (relayIndex r n slots m p (.pad a)) = 8 := by
  rw [index_pad]
  simp only [tag, Nat.not_lt_of_ge (Nat.le_add_right _ _), ↓reduceIte, Nat.add_sub_cancel_left]
  split <;> omega

@[simp] private theorem userAt_main {r n slots m p : ℕ}
    (v : Gap.Node (Users (Fin r × Fin n) (Fin slots))) :
    userAt m (relayIndex r n slots m p (.main v)) =
      (userIndex r n slots (Gap.nodeEquiv v).2).val := by
  have hs : stage v < 6 := (Gap.nodeEquiv v).1.isLt
  simp [userAt, index_main, Nat.add_mul_div_left _ _ (by decide : 0 < 6), Nat.div_eq_of_lt hs]

private theorem tag_computable {A : Type} [Primcodable A] {m k i : A → ℕ}
    (hm : Computable m) (hk : Computable k) (hi : Computable i) :
    Computable (fun a => tag (m a) (k a) (i a)) := by
  have hd := comp_nat_sub hi hm
  have hk6 := comp_nat_mul hk (Computable.const 6)
  exact comp_ite (comp_nat_lt hi hm) (Computable.const 6)
    (comp_ite (comp_nat_lt hd hk6) (comp_nat_mod hd (Computable.const 6))
      (comp_ite (comp_nat_lt hd (comp_nat_add hk6 hm)) (Computable.const 7)
        (Computable.const 8)))

private def tagLevel (t : ℕ) : ℕ :=
  if t = 6 then 0 else
    if t = 7 then 6 else
      if t = 8 then 3 else
        if t = 5 then 5 else
          if t = 3 then 4 else if t = 4 then 4 else t + 1

private theorem tagLevel_computable : Computable tagLevel := by
  have eq (n : ℕ) : Computable (fun t : ℕ => decide (t = n)) :=
    comp_eq Computable.id (Computable.const n)
  exact comp_ite (eq 6) (Computable.const 0) (comp_ite (eq 7) (Computable.const 6)
    (comp_ite (eq 8) (Computable.const 3) (comp_ite (eq 5) (Computable.const 5)
      (comp_ite (eq 3) (Computable.const 4) (comp_ite (eq 4) (Computable.const 4)
        (comp_nat_add Computable.id (Computable.const 1)))))))

private def terminalCode (bank main m k t : ℕ) : QCode :=
  if t = bank then natCode 1 else
    if decide (t = main) && decide (m = 0) then natCode (2 ^ ((k + 1) / 2)) else natCode 0

private theorem terminalCode_computable {A : Type} [Primcodable A] (bank main : ℕ)
    {m k t : A → ℕ} (hm : Computable m) (hk : Computable k) (ht : Computable t) :
    Computable (fun a => terminalCode bank main (m a) (k a) (t a)) := by
  have hpow := comp_nat_pow (Computable.const 2)
    (comp_nat_div (comp_nat_add hk (Computable.const 1)) (Computable.const 2))
  exact comp_ite (comp_eq ht (Computable.const bank)) (Computable.const (natCode 1))
    (comp_ite ((comp_and (comp_eq ht (Computable.const main))
      (comp_eq hm (Computable.const 0))).of_eq fun _ => by simp)
      (natCode_computable.comp hpow) (Computable.const (natCode 0)))

private def gateCode (h : Bool → ℚ) (i : ℕ) : QCode :=
  if i % 2 = 0 then QCode.ofRat (h false) else QCode.ofRat (h true)

private theorem gateCode_computable (h : Bool → ℚ) : Computable (gateCode h) :=
  comp_ite (comp_eq (comp_nat_mod Computable.id (Computable.const 2)) (Computable.const 0))
    (Computable.const _) (Computable.const _)

@[simp] private theorem gateCode_correct {r n slots : ℕ} (h : Bool → ℚ)
    (i : Users (Fin r × Fin n) (Fin slots)) :
    (gateCode h (userIndex r n slots i)).val = h i.2 := by
  rcases i with ⟨i, _ | _⟩ <;> simp [gateCode]

private def wireCode (core : ℕ → ℕ → QCode) (h : Bool → ℚ) (p : ℕ)
    (vt ut v u : ℕ) : QCode :=
  if vt = 0 ∧ ut = 6 then natCode 1 else
  if vt = 7 ∧ ut = 5 then natCode 1 else
  if vt = 8 ∧ ut = 1 then
    if u = 0 then QCode.ofRat (h false) else natCode 0
  else if vt = 3 ∧ ut = 8 then
    if v = 0 then gateCode h v else natCode 0
  else if vt = 4 ∧ ut = 2 then core v u
  else if v = u then
    if vt = 1 ∧ ut = 0 then gateCode h v else
    if vt = 2 ∧ ut = 1 then gateCode h v else
    if vt = 3 ∧ ut = 1 then
      if p = 0 ∨ v ≠ 0 then gateCode h v else natCode 0
    else if vt = 5 ∧ ut = 3 then QCode.mul (gateCode h v) (1,0,1)
    else if vt = 5 ∧ ut = 4 then QCode.mul (gateCode h v) (1,0,1)
    else natCode 0
  else natCode 0

set_option maxHeartbeats 1200000 in
private theorem wireCode_computable {A : Type} [Primcodable A]
    {core : A → ℕ → ℕ → QCode}
    (h : Bool → ℚ) {p vt ut v u : A → ℕ}
    (hp : Computable p) (hvt : Computable vt) (hut : Computable ut)
    (hv : Computable v) (hu : Computable u)
    (hc : Computable (fun t => core t (v t) (u t))) :
    Computable (fun a => wireCode (core a) h (p a) (vt a) (ut a) (v a) (u a)) := by
  have htag (i j : ℕ) : Computable (fun a => decide (vt a = i ∧ ut a = j)) :=
    (comp_and (comp_eq hvt (Computable.const i)) (comp_eq hut (Computable.const j))).of_eq
      (fun a => by simp)
  have hz : Computable (fun _ : A => natCode 0) := Computable.const _
  have hone : Computable (fun _ : A => natCode 1) := Computable.const _
  have hvzero := comp_eq hv (Computable.const 0)
  have huzero := comp_eq hu (Computable.const 0)
  have hgate := (gateCode_computable h).comp hv
  have hhalf := QCode.mul_comp.comp hgate (Computable.const (1,0,1))
  have hs : Computable (fun a => decide (p a = 0 ∨ v a ≠ 0)) := by
    refine (Computable.cond (comp_eq hp (Computable.const 0)) (Computable.const true)
      (Computable.cond hvzero (Computable.const false) (Computable.const true))).of_eq ?_
    intro a
    by_cases hpa : p a = 0 <;> by_cases hva : v a = 0 <;> simp [hpa, hva]
  unfold wireCode
  exact comp_ite (htag 0 6) hone (comp_ite (htag 7 5) hone
    (comp_ite (htag 8 1) (comp_ite huzero (Computable.const _) hz)
    (comp_ite (htag 3 8) (comp_ite hvzero hgate hz)
    (comp_ite (htag 4 2) hc
    (comp_ite (comp_eq hv hu) (comp_ite (htag 1 0) hgate
      (comp_ite (htag 2 1) hgate (comp_ite (htag 3 1) (comp_ite hs hgate hz)
        (comp_ite (htag 5 3) hhalf (comp_ite (htag 5 4) hhalf hz))))) hz)))))

/-- The first scalar user is the focus of the padding paths. -/
def focus {r n slots : ℕ} (hr : 0 < r) (hn : 0 < n) (hs : 0 < slots) :
    Users (Fin r × Fin n) (Fin slots) :=
  (((⟨0, hr⟩, ⟨0, hn⟩), ⟨0, hs⟩), false)

private theorem focus_index {r n slots : ℕ} (hr : 0 < r) (hn : 0 < n) (hs : 0 < slots) :
    (userIndex r n slots (focus hr hn hs)).val = 0 := by
  simp [userIndex_val, vertexIndex_val, focus]

private theorem user_eq {r n slots : ℕ} (i j : Users (Fin r × Fin n) (Fin slots)) :
    (userIndex r n slots i).val = (userIndex r n slots j).val ↔ i = j :=
  Fin.ext_iff.symm.trans (Equiv.apply_eq_iff_eq _)

set_option maxHeartbeats 1500000 in
private theorem wireCode_correct {r n slots m p : ℕ}
    (C : ScalarIC (Users (Fin r × Fin n) (Fin slots))) (h : Bool → ℚ)
    (hr : 0 < r) (hn : 0 < n) (hs : 0 < slots) (core : ℕ → ℕ → QCode)
    (hcore : ∀ i j, (core (userIndex r n slots i) (userIndex r n slots j)).val = C.gain i j)
    (v u : AugNode m p (Users (Fin r × Fin n) (Fin slots))) :
    (wireCode core h p
      (tag m (K r n slots) (relayIndex r n slots m p v))
      (tag m (K r n slots) (relayIndex r n slots m p u))
      (userAt m (relayIndex r n slots m p v)) (userAt m (relayIndex r n slots m p u))).val =
      Gap.augGain C (fun i => h i.2) (focus hr hn hs) m p v u := by
  have hzero (i : Users (Fin r × Fin n) (Fin slots)) :
      (userIndex r n slots i).val = 0 ↔ i = focus hr hn hs := by
    rw [← focus_index hr hn hs, user_eq]
  have hh : QCode.val (1,0,1) = (2 : ℚ)⁻¹ := by norm_num [QCode.val]
  cases v <;> cases u
  all_goals repeat' first | cases_type Gap.Node
  all_goals
    simp [wireCode, stage, Gap.nodeEquiv, Gap.augGain, Gap.gain,
      user_eq, hzero, hcore, div_eq_mul_inv, focus]
  all_goals split_ifs <;> simp_all [gateCode_correct, hh]

section Family

variable {slots : ℕ} {count r m p : ℕ → ℕ}
  {E : (e : ℕ) → EdgeSet (Fin (count e)) (Fin slots)}
  (A : GraphAccess count E) (l : Links) (h : Bool → ℚ)

private abbrev countUsers (e : ℕ) := K (r e) (count e) slots

private abbrev size (e : ℕ) := relayCount (r e) (count e) slots (m e) (p e)

private def codedLevel (e i : ℕ) :=
  tagLevel (tag (m e) (countUsers (slots := slots) (r := r) (count := count) e) i)

private def codedSource (e i : ℕ) :=
  terminalCode 6 0 (m e) (countUsers (slots := slots) (r := r) (count := count) e)
    (tag (m e) (countUsers (slots := slots) (r := r) (count := count) e) i)

private def codedSink (e i : ℕ) :=
  terminalCode 7 5 (m e) (countUsers (slots := slots) (r := r) (count := count) e)
    (tag (m e) (countUsers (slots := slots) (r := r) (count := count) e) i)

private def codedGain (e i j : ℕ) :=
  let k := countUsers (slots := slots) (r := r) (count := count) e
  wireCode (coreCode (adjacent A e) l) h (p e) (tag (m e) k i) (tag (m e) k j)
    (userAt (m e) i) (userAt (m e) j)

/-- Produce the table using the supplied dimensions and the base graph access. -/
abbrev encode : ℕ → Network :=
  build (size (slots := slots) (count := count) (r := r) (m := m) (p := p))
    (codedLevel (slots := slots) (count := count) (r := r) (m := m))
    (codedSource (slots := slots) (count := count) (r := r) (m := m))
    (codedSink (slots := slots) (count := count) (r := r) (m := m))
    (codedGain (r := r) (m := m) (p := p) A l h)

set_option maxHeartbeats 4000000 in
theorem encode_computable (hc : Computable count) (hr : Computable r)
    (hm : Computable m) (hp : Computable p) :
    Computable (encode (r := r) (m := m) (p := p) A l h) := by
  have hk : Computable (countUsers (slots := slots) (r := r) (count := count)) :=
    comp_nat_mul (comp_nat_mul (comp_nat_mul hr hc) (Computable.const slots))
      (Computable.const 2)
  have hsize : Computable (size (slots := slots) (count := count) (r := r) (m := m) (p := p)) :=
    comp_nat_add hm (comp_nat_add (comp_nat_mul hk (Computable.const 6)) (comp_nat_add hm hp))
  have hm' := hm.comp (Computable.fst : Computable (Prod.fst : ℕ × ℕ → ℕ))
  have hk' := hk.comp (Computable.fst : Computable (Prod.fst : ℕ × ℕ → ℕ))
  have ht := tag_computable hm' hk' Computable.snd
  have hg : Computable (fun t : ℕ × ℕ × ℕ => codedGain (r := r) (m := m) (p := p) A l h
      t.1 t.2.1 t.2.2) := by
    have he : Computable (Prod.fst : ℕ × ℕ × ℕ → ℕ) := Computable.fst
    have hi : Computable (fun t : ℕ × ℕ × ℕ => t.2.1) :=
      Computable.fst.comp Computable.snd
    have hj : Computable (fun t : ℕ × ℕ × ℕ => t.2.2) :=
      Computable.snd.comp Computable.snd
    have hm'' := hm.comp he
    have hk'' := hk.comp he
    have hc' : Computable (fun t : ℕ × ℕ × ℕ => coreCode (adjacent A t.1) l t.2.1 t.2.2) :=
      coreCode_computable (A := ℕ) (adj := adjacent A) (adjacent_computable A hc) l
    have hti := tag_computable hm'' hk'' hi
    have htj := tag_computable hm'' hk'' hj
    have hui : Computable (fun t : ℕ × ℕ × ℕ => userAt (m t.1) t.2.1) :=
      comp_nat_div (comp_nat_sub hi hm'') (Computable.const 6)
    have huj : Computable (fun t : ℕ × ℕ × ℕ => userAt (m t.1) t.2.2) :=
      comp_nat_div (comp_nat_sub hj hm'') (Computable.const 6)
    have hcore := hc'.comp (he.pair (hui.pair huj))
    unfold codedGain
    exact wireCode_computable h (hp.comp he) hti htj hui huj hcore
  exact build_computable hsize (Computable₂.mk (tagLevel_computable.comp ht))
    (Computable₂.mk (terminalCode_computable 6 0 hm' hk' ht))
    (Computable₂.mk (terminalCode_computable 7 5 hm' hk' ht)) hg

theorem encode_nodes (e : ℕ) :
    nodeCount (encode (r := r) (m := m) (p := p) A l h e) =
      2 * m e + 6 * (r e * count e * slots * 2) + p e + 2 := by
  change relayCount (r e) (count e) slots (m e) (p e) + 2 = _
  unfold relayCount K
  omega

@[simp] theorem encode_direct (e : ℕ) :
    (encode (r := r) (m := m) (p := p) A l h e).2.1.val = 0 := by
  simp

private theorem card_users (e : ℕ) :
    Fintype.card (Users (Fin (r e) × Fin (count e)) (Fin slots)) = K (r e) (count e) slots := by
  simp [Users, Vertex]

set_option maxHeartbeats 1500000 in
/-- The decoded levels and all decoded rational gains are exactly those of
the augmented channel. -/
theorem decodeOn_encode (e : ℕ) (hr : 0 < r e) (hn : 0 < count e) (hs : 0 < slots) :
    decodeOn (encode (r := r) (m := m) (p := p) A l h e)
        (relayIndex (r e) (count e) slots (m e) (p e)) =
      Gap.augChannel (channel (copyEdges (B := Fin (r e)) (E e)) l)
        (fun i => h i.2) (focus hr hn hs) (m e) (p e) := by
  apply decodeOn_build
  · intro v
    cases v with
    | main v => cases v <;> simp [codedLevel, stage, Gap.nodeEquiv, tagLevel,
        Gap.augChannel, Gap.augLevel, Gap.level]
    | first a | last a | pad a =>
      simp [codedLevel, tagLevel, Gap.augChannel, Gap.augLevel]
  · intro v
    cases v with
    | main v =>
      cases v <;> simp [codedSource, stage, Gap.nodeEquiv, terminalCode,
        Gap.augChannel, Gap.augSource, card_users (r := r) (count := count) (slots := slots) e,
        Gap.endpointGain]
      split <;> simp [Nat.cast_pow]
    | first a | last a | pad a =>
      simp [codedSource, terminalCode, Gap.augChannel, Gap.augSource]
  · intro v
    cases v with
    | main v =>
      cases v <;> simp [codedSink, stage, Gap.nodeEquiv, terminalCode,
        Gap.augChannel, Gap.augSink, card_users (r := r) (count := count) (slots := slots) e,
        Gap.endpointGain]
      split <;> simp [Nat.cast_pow]
    | first a | last a | pad a =>
      simp [codedSink, terminalCode, Gap.augChannel, Gap.augSink]
  · intro v u
    exact wireCode_correct _ h hr hn hs _ (coreCode_correct A l e) v u

theorem decode_capacity (e : ℕ) (hr : 0 < r e) (hn : 0 < count e) (hs : 0 < slots) :
    (decode (encode (r := r) (m := m) (p := p) A l h e)).averageCapacity =
      (Gap.augChannel (channel (copyEdges (B := Fin (r e)) (E e)) l)
        (fun i => h i.2) (focus hr hn hs) (m e) (p e)).averageCapacity := by
  rw [← decodeOn_capacity _ (relayIndex (r e) (count e) slots (m e) (p e)),
    decodeOn_encode A l h e hr hn hs]

end Family

end Networks.GapAugEncode
