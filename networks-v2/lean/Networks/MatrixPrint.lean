import Networks.MatrixReadSyntax
import Networks.Register
import Capacity.LINBridge
import Capacity.LayoutSerialization

/-! The finite words printed from the serialized game tables. The levels below
count printed instructions. A machine implementation may insert idle ticks
while computing them. -/

namespace Networks.MatrixPrint

open Capacity Networks.MatrixRead
open Nat.Partrec (Code)

private def letterCode : Letter ≃ Bool × Bool where
  toFun
    | .B => (false, false)
    | .D => (false, true)
    | .J => (true, false)
    | .adjJ => (true, true)
  invFun
    | (false, false) => .B
    | (false, true) => .D
    | (true, false) => .J
    | (true, true) => .adjJ
  left_inv x := by cases x <;> rfl
  right_inv := by rintro ⟨a, b⟩; cases a <;> cases b <;> rfl

instance : Primcodable Letter := Primcodable.ofEquiv (Bool × Bool) letterCode

private abbrev TickCode := Bool ⊕ Letter ⊕ Bool ⊕ Bool

private def tickCode : Tick ≃ TickCode where
  toFun
    | .start => .inl false
    | .idle => .inl true
    | .mul l => .inr (.inl l)
    | .add b => .inr (.inr (.inl b))
    | .test => .inr (.inr (.inr false))
    | .reward => .inr (.inr (.inr true))
  invFun
    | .inl false => .start
    | .inl true => .idle
    | .inr (.inl l) => .mul l
    | .inr (.inr (.inl b)) => .add b
    | .inr (.inr (.inr false)) => .test
    | .inr (.inr (.inr true)) => .reward
  left_inv x := by cases x <;> rfl
  right_inv := by
    rintro (b | l | b | b)
    · cases b <;> rfl
    · rfl
    · rfl
    · cases b <;> rfl

instance : Primcodable Tick := Primcodable.ofEquiv TickCode tickCode

/-- A signed term stores its factors in multiplication-tick order, so its
rightmost factor is first. The Boolean is true for a negative term. -/
abbrev Term := Bool × List Letter

abbrev Row := List Term

abbrev Table := ℕ × ℕ × List ℕ × List Bool

def unitRow : Row := [(false, [.J, .adjJ]), (true, [])]

def shiftRow (i : ℕ) : Row := [(false, [.B] ++ List.replicate i .J ++ [.B])]

def answerWord (i : ℕ) : List Letter :=
  [.B] ++ List.replicate i .J ++ [.D] ++ List.replicate i .adjJ ++ [.B]

def questionRow (x : ℕ) : Row :=
  ((List.range 16).map fun a => (false, answerWord (16 * x + a))) ++ [(true, [.B])]

def lossRow (i h : ℕ) : Row := [(false, answerWord h ++ answerWord i)]

def leftQuestion (g : Table) (t : ℕ) : ℕ := g.2.2.1.getD (2 * t) 0

def rightQuestion (g : Table) (t : ℕ) : ℕ := g.2.2.1.getD (1 + 2 * t) 0

def losing (g : Table) (t a b : ℕ) : Bool :=
  g.2.2.2.getD (b + 16 * (a + 16 * t)) false

def answerPair (g : Table) (t a b : ℕ) : List Row :=
  bif losing g t a b then
    [lossRow (16 * leftQuestion g t + a) (16 * rightQuestion g t + b)]
  else []

def losingAnswers (g : Table) (t a : ℕ) : List Row :=
  (List.range 16).flatMap (answerPair g t a)

def losingTest (g : Table) (t : ℕ) : List Row :=
  (List.range 16).flatMap (losingAnswers g t)

def losingRows (g : Table) : List Row :=
  (List.range g.2.1).flatMap (losingTest g)

/-- Enumerate each test position independently, including repeated tests. -/
def rows (g : Table) (m : ℕ) : List Row :=
  [unitRow] ++ ((List.range (m - 1)).map fun i => shiftRow (i + 1)) ++
    (List.range g.1).map questionRow ++ losingRows g

theorem unitRow_mem (g : Table) (m : ℕ) : unitRow ∈ rows g m := by
  simp [rows]

theorem shiftRow_mem (g : Table) {m i : ℕ} (hi : 0 < i) (him : i < m) :
    shiftRow i ∈ rows g m := by
  have hm : i - 1 < m - 1 := by omega
  have hmap : shiftRow i ∈ (List.range (m - 1)).map (fun i => shiftRow (i + 1)) :=
    List.mem_map.mpr ⟨i - 1, List.mem_range.mpr hm, congrArg shiftRow (by omega)⟩
  simp [rows, hmap]

theorem questionRow_mem {g : Table} (m : ℕ) {x : ℕ} (hx : x < g.1) :
    questionRow x ∈ rows g m := by
  have hmap : questionRow x ∈ (List.range g.1).map questionRow :=
    List.mem_map.mpr ⟨x, List.mem_range.mpr hx, rfl⟩
  simp [rows, hmap]

private theorem tableQuestion (g : FiniteGame 16) (t : Fin g.tests) (b : Bool) :
    g.encode.2.2.1.getD ((bif b then 1 else 0) + 2 * t.val) 0 =
      (g.question (t, b)).val := by
  have hi : (g.occurrenceIndex (t, b)).val = (bif b then 1 else 0) + 2 * t.val := by
    cases b <;> rfl
  change (List.ofFn _).getD _ _ = _
  rw [← hi, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn, Equiv.symm_apply_apply]

private theorem tableLosing (g : FiniteGame 16) (t : Fin g.tests) (a b : Fin 16) :
    losing g.encode t.val a.val b.val = decide ((a,b) ∈ g.losing t) := by
  let e : (Fin g.tests × Fin 16) × Fin 16 ≃ Fin (g.tests * 16 * 16) :=
    (Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv
  have hi : (e ((t, a), b)).val = b.val + 16 * (a.val + 16 * t.val) := rfl
  change (List.ofFn (fun i => decide (((e.symm i).1.2, (e.symm i).2) ∈
    g.losing (e.symm i).1.1))).getD _ _ = _
  rw [← hi, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn, Equiv.symm_apply_apply]

/-- Every losing answer pair at every actual test position has a printed row. -/
theorem lossRow_mem (g : FiniteGame 16) (m : ℕ) (t : Fin g.tests) (a b : Fin 16)
    (h : (a, b) ∈ g.losing t) :
    lossRow (16 * (g.question (t, false)).val + a.val)
      (16 * (g.question (t, true)).val + b.val) ∈ rows g.encode m := by
  apply List.mem_append.mpr
  right
  apply List.mem_flatMap.mpr
  refine ⟨t.val, List.mem_range.mpr t.isLt, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨a.val, List.mem_range.mpr a.isLt, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨b.val, List.mem_range.mpr b.isLt, ?_⟩
  have hl : leftQuestion g.encode t.val = (g.question (t, false)).val := by
    simpa [leftQuestion] using tableQuestion g t false
  have hr : rightQuestion g.encode t.val = (g.question (t, true)).val := by
    simpa [rightQuestion] using tableQuestion g t true
  rw [answerPair, tableLosing, decide_eq_true h]
  simp [hl, hr]

/-- The signed sum has at most seventeen terms in every printed row. -/
theorem terms_le {g : Table} {m : ℕ} {r : Row} (hr : r ∈ rows g m) :
    r.length ≤ 17 := by
  simp only [rows, List.mem_append, List.mem_singleton] at hr
  rcases hr with ((hr | hr) | hr) | hr
  · subst r
    decide
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
    simp [shiftRow]
  · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
    simp [questionRow]
  · obtain ⟨t, _, ht⟩ := List.mem_flatMap.mp hr
    obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp ht
    obtain ⟨b, _, hb⟩ := List.mem_flatMap.mp ha
    by_cases h : losing g t a b = true
    · simp [answerPair, h] at hb
      subst r
      simp [lossRow]
    · simp [answerPair, Bool.eq_false_of_not_eq_true h] at hb

private theorem replicate_prim {α : Type} [Primcodable α] (a : α) :
    Primrec (fun n : ℕ => List.replicate n a) :=
  (Primrec.list_map Primrec.list_range (Primrec.const a).to₂).of_eq (fun _ => by simp)

private theorem answerWord_prim : Primrec answerWord := by
  unfold answerWord
  exact Primrec.list_append.comp
    (Primrec.list_append.comp
      (Primrec.list_append.comp
        (Primrec.list_append.comp (Primrec.const _) (replicate_prim _))
        (Primrec.const _))
      (replicate_prim _))
    (Primrec.const _)

private theorem shiftRow_prim : Primrec shiftRow := by
  unfold shiftRow
  exact Primrec.list_cons.comp (Primrec.pair (Primrec.const _)
    (Primrec.list_append.comp (Primrec.list_append.comp (Primrec.const _)
      (replicate_prim _)) (Primrec.const _))) (Primrec.const _)

private theorem index_prim : Primrec₂ (fun x a : ℕ => 16 * x + a) :=
  (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 16) Primrec.fst) Primrec.snd).to₂

private theorem questionRow_prim : Primrec questionRow := by
  unfold questionRow
  exact Primrec.list_append.comp
    (Primrec.list_map (Primrec.const _) ((Primrec.const false).pair
      (answerWord_prim.comp (index_prim.comp Primrec.fst Primrec.snd))).to₂)
    (Primrec.const _)

private theorem answerPair_prim : Primrec (fun p : Table × ℕ × ℕ × ℕ =>
    answerPair p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have hg : Primrec (fun p : Table × ℕ × ℕ × ℕ => p.1) := Primrec.fst
  have ht : Primrec (fun p : Table × ℕ × ℕ × ℕ => 2 * p.2.1) :=
    Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.snd)
  have hleft := (Primrec.list_getD 0).comp
    ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).comp hg) ht
  have hright := (Primrec.list_getD 0).comp
    ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).comp hg)
    (Primrec.nat_add.comp (Primrec.const 1) ht)
  have ha : Primrec (fun p : Table × ℕ × ℕ × ℕ => p.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hb : Primrec (fun p : Table × ℕ × ℕ × ℕ => p.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hlose := (Primrec.list_getD false).comp
    ((Primrec.snd.comp (Primrec.snd.comp Primrec.snd)).comp hg)
    (Primrec.nat_add.comp hb (Primrec.nat_mul.comp (Primrec.const 16)
      (Primrec.nat_add.comp ha
        (Primrec.nat_mul.comp (Primrec.const 16) (Primrec.fst.comp Primrec.snd)))))
  have hword := Primrec.list_append.comp (answerWord_prim.comp (index_prim.comp hright hb))
    (answerWord_prim.comp (index_prim.comp hleft ha))
  exact hlose.cond (Primrec.list_cons.comp
    (Primrec.list_cons.comp ((Primrec.const false).pair hword) (Primrec.const []))
    (Primrec.const [])) (Primrec.const [])

private theorem losingAnswers_prim :
    Primrec (fun p : (Table × ℕ) × ℕ => losingAnswers p.1.1 p.1.2 p.2) := by
  unfold losingAnswers
  exact Primrec.list_flatMap (Primrec.const (List.range 16))
    (answerPair_prim.comp
      ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
        ((Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).pair
          ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)))).to₂

private theorem losingTest_prim : Primrec₂ losingTest := by
  change Primrec (fun p : Table × ℕ => losingTest p.1 p.2)
  exact Primrec.list_flatMap (Primrec.const (List.range 16)) losingAnswers_prim.to₂

private theorem losingRows_prim : Primrec losingRows :=
  Primrec.list_flatMap (Primrec.list_range.comp (Primrec.fst.comp Primrec.snd)) losingTest_prim

private theorem rows_prim : Primrec₂ rows := by
  change Primrec (fun p : Table × ℕ => rows p.1 p.2)
  unfold rows
  exact Primrec.list_append.comp
    (Primrec.list_append.comp
      (Primrec.list_append.comp (Primrec.const [unitRow])
        (Primrec.list_map (Primrec.list_range.comp (Primrec.nat_sub.comp Primrec.snd
          (Primrec.const 1))) ((shiftRow_prim.comp Primrec.succ).comp Primrec.snd).to₂))
      (Primrec.list_map (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst))
        (questionRow_prim.comp Primrec.snd).to₂))
    (losingRows_prim.comp Primrec.fst)

def termTicks (term : Term) : List Tick :=
  term.2.map Tick.mul ++ [.add term.1]

def rowTicks (row : Row) : List Tick :=
  row.flatMap termTicks ++ [.test]

def printStage (g : Table) (m : ℕ) : List Tick :=
  [.start] ++ (rows g m).flatMap rowTicks ++ [.reward]

section Readback

variable {N : ℕ} (P : Mat N) (X : Letter → Mat N)

/-- Evaluate a word by multiplying on the left as each letter is read. -/
noncomputable def evalWord (letters : List Letter) : Mat N :=
  letters.foldl (fun Z letter => X letter * Z) P

noncomputable def evalRow (row : Row) : Mat N :=
  (row.map fun term => Tick.sign term.1 • evalWord P X term.2).sum

private theorem fold_replicate (l : Letter) (i : ℕ) (Z : Mat N) :
    (List.replicate i l).foldl (fun Z letter => X letter * Z) Z = X l ^ i * Z := by
  induction i generalizing Z with
  | zero => simp
  | succ i ih =>
    rw [List.replicate_succ, List.foldl_cons, ih, pow_succ, mul_assoc]

/-- The factor stream for one answer has the intended order. -/
theorem evalWord_answerWord (hB : X .B * P = X .B) (i : ℕ) :
    evalWord P X (answerWord i) = X .B * X .adjJ ^ i * X .D * X .J ^ i * X .B := by
  simp [evalWord, answerWord, List.foldl_append, fold_replicate, hB, mul_assoc]

/-- The stream for a losing product reads the right-hand answer first. -/
theorem evalRow_lossRow (hB : X .B * P = X .B) (i h : ℕ) :
    evalRow P X (lossRow i h) =
      (1 / 32 : ℝ) • (evalWord P X (answerWord i) * evalWord P X (answerWord h)) := by
  simp [evalRow, lossRow, Tick.sign, Tick.coeff, evalWord, answerWord, List.foldl_append,
    fold_replicate, hB, mul_assoc]

theorem evalRow_unitRow (hJ : X .J * P = X .J) :
    evalRow P X unitRow = (1 / 32 : ℝ) • (X .adjJ * X .J - P) := by
  simp [evalRow, unitRow, Tick.sign, Tick.coeff, evalWord, hJ, sub_eq_add_neg]

theorem evalRow_shiftRow (hB : X .B * P = X .B) (i : ℕ) :
    evalRow P X (shiftRow i) = (1 / 32 : ℝ) • (X .B * X .J ^ i * X .B) := by
  simp [evalRow, shiftRow, Tick.sign, Tick.coeff, evalWord, List.foldl_append,
    fold_replicate, hB, mul_assoc]

theorem evalRow_questionRow (hB : X .B * P = X .B) (x : ℕ) :
    evalRow P X (questionRow x) = (1 / 32 : ℝ) •
      (((List.range 16).map fun a => evalWord P X (answerWord (16 * x + a))).sum - X .B) := by
  rw [smul_sub, List.smul_sum]
  simp [evalRow, questionRow, Tick.sign, Tick.coeff, List.map_map, Function.comp_def,
    show evalWord P X [Letter.B] = X .B from hB, sub_eq_add_neg]

/-- Iterate the reader updates over a finite list of instructions. -/
noncomputable def execute (ticks : List Tick) (state : Mat N × Mat N) : Mat N × Mat N :=
  ticks.foldl (fun s t => (t.nextZ P X s.1, t.nextY s.1 s.2)) state

private theorem execute_append (left right : List Tick) (s : Mat N × Mat N) :
    execute P X (left ++ right) s = execute P X right (execute P X left s) := by
  simp [execute, List.foldl_append]

private theorem execute_mul (letters : List Letter) (z y : Mat N) :
    execute P X (letters.map Tick.mul) (z, y) =
      (letters.foldl (fun Z letter => X letter * Z) z, y) := by
  induction letters generalizing z with
  | nil => rfl
  | cons l ls ih =>
    change execute P X (ls.map Tick.mul) (X l * z, y) = _
    exact ih (X l * z)

private theorem execute_term (term : Term) (y : Mat N) :
    execute P X (termTicks term) (P, y) =
      (P, y + Tick.sign term.1 • evalWord P X term.2) := by
  rw [termTicks, execute_append, execute_mul]
  rfl

/-- Immediately before a row's test tick, the sum register contains its
signed word sum with the fixed scaling from the term ticks. -/
theorem execute_before_test (row : Row) (y : Mat N) :
    execute P X (row.flatMap termTicks) (P, y) = (P, y + evalRow P X row) := by
  induction row generalizing y with
  | nil => simp [evalRow, execute]
  | cons term row ih =>
    rw [List.flatMap_cons, execute_append, execute_term, ih]
    simp [evalRow, add_assoc]

/-- Every printed row ends with a test that clears the sum and starts a new word. -/
theorem execute_row (row : Row) (y : Mat N) :
    execute P X (rowTicks row) (P, y) = (P, 0) := by
  rw [rowTicks, execute_append, execute_before_test]
  rfl

end Readback

private theorem termTicks_prim : Primrec termTicks := by
  unfold termTicks
  exact Primrec.list_append.comp
    (Primrec.list_map Primrec.snd ((Primrec.dom_finite Tick.mul).comp Primrec.snd).to₂)
    (Primrec.list_cons.comp ((Primrec.dom_finite Tick.add).comp Primrec.fst) (Primrec.const []))

private theorem rowTicks_prim : Primrec rowTicks :=
  Primrec.list_append.comp (Primrec.list_flatMap Primrec.id
    (termTicks_prim.comp Primrec.snd).to₂) (Primrec.const [Tick.test])

theorem printStage_prim : Primrec₂ printStage := by
  change Primrec (fun p : Table × ℕ => printStage p.1 p.2)
  exact Primrec.list_append.comp
    (Primrec.list_append.comp (Primrec.const [Tick.start])
      (Primrec.list_flatMap (rows_prim.comp Primrec.fst Primrec.snd)
        (rowTicks_prim.comp Primrec.snd).to₂))
    (Primrec.const [Tick.reward])

def indexCode (j : ℕ) : Code := Denumerable.ofNat Code j

variable {v : ℝ} (F : FiniteGames 16 v)

def need (j : ℕ) : ℕ := 16 * (F.game (indexCode j)).questions

/-- The running maximum of the number of answer occurrences. -/
def slots (F : FiniteGames 16 v) (j : ℕ) : ℕ :=
  Nat.rec (need F 0) (fun i m => max m (need F (i + 1))) j

theorem need_le_slots (j : ℕ) : need F j ≤ slots F j := by
  cases j with
  | zero => rfl
  | succ j => exact le_max_right _ _

theorem slots_mono : Monotone (slots F) :=
  monotone_nat_of_le_succ (fun _j => le_max_left _ _)

theorem slots_pos (j : ℕ) : 0 < slots F j := by
  apply lt_of_lt_of_le _ (need_le_slots F j)
  have hg := (F.game (indexCode j)).tests_pos
  have hq := ((F.game (indexCode j)).question (⟨0, hg⟩, false)).isLt
  unfold need
  omega

variable (hF : Computable (fun c => (F.game c).encode))

include hF in
theorem slots_comp : Computable (slots F) := by
  have hneed : Computable (need F) :=
    Primrec.nat_mul.to_comp.comp (Computable.const 16)
      (Computable.fst.comp (hF.comp (Computable.ofNat Code)))
  exact Computable.nat_rec (h := fun _ p => max p.2 (need F (p.1 + 1)))
    Computable.id (Computable.const (need F 0))
    (Primrec.nat_max.to_comp.comp (Computable.snd.comp Computable.snd)
      (hneed.comp (Computable.succ.comp (Computable.fst.comp Computable.snd)))).to₂

def stageTicks (j : ℕ) : List Tick :=
  printStage (F.game (indexCode j)).encode (slots F j)

include hF in
theorem stageTicks_comp : Computable (stageTicks F) :=
  printStage_prim.to_comp.comp (hF.comp (Computable.ofNat Code)) (slots_comp F hF)

/-- Receiving levels at the end of each printed stage. -/
def level (F : FiniteGames 16 v) (j : ℕ) : ℕ :=
  Nat.rec (stageTicks F 0).length (fun i k => k + (stageTicks F (i + 1)).length) j

private theorem stageTicks_length_pos (j : ℕ) : 0 < (stageTicks F j).length := by
  simp [stageTicks, printStage]

theorem level_strict : StrictMono (level F) :=
  strictMono_nat_of_lt_succ (fun j => Nat.lt_add_of_pos_right (stageTicks_length_pos F (j + 1)))

theorem level_pos (j : ℕ) : 0 < level F j :=
  (stageTicks_length_pos F 0).trans_le ((level_strict F).monotone (Nat.zero_le j))

include hF in
theorem level_comp : Computable (level F) := by
  have hc := Computable.list_length.comp (stageTicks_comp F hF)
  exact Computable.nat_rec (h := fun _ p => p.2 + (stageTicks F (p.1 + 1)).length)
    Computable.id (Computable.const (level F 0))
    (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      (hc.comp (Computable.succ.comp (Computable.fst.comp Computable.snd)))).to₂

def schedule (hF : Computable (fun c => (F.game c).encode)) : Register.Schedule where
  level := level F
  slots := slots F
  level_comp := level_comp F hF
  slots_comp := slots_comp F hF
  level_pos := level_pos F
  level_strict := level_strict F
  slots_pos := slots_pos F
  slots_mono := slots_mono F

private theorem length_rows_le_ticks (rs : List Row) :
    rs.length ≤ (rs.flatMap rowTicks).length := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.flatMap_cons, List.length_cons, List.length_append, rowTicks]
    omega

theorem slots_le_level (j : ℕ) : slots F j ≤ level F j := by
  have h := length_rows_le_ticks (rows (F.game (indexCode j)).encode (slots F j))
  simp only [rows, List.length_append, List.length_singleton, List.length_map,
    List.length_range] at h
  have hl : (stageTicks F j).length ≤ level F j := by
    cases j with
    | zero => rfl
    | succ j => exact Nat.le_add_left _ _
  simp only [stageTicks, printStage, rows, List.length_append, List.length_singleton] at hl
  omega

theorem exists_schedule :
    ∃ (v : ℝ) (_ : 0 < v) (F : FiniteGames 16 v)
      (hF : Computable (fun c => (F.game c).encode)),
      (∀ j, need F j ≤ (schedule F hF).slots j) ∧
      (∀ j, (schedule F hF).slots j ≤ (schedule F hF).level j + 1) := by
  obtain ⟨v, hv, F, hF⟩ := Capacity.LIN.effective_games
  exact ⟨v, hv, F, hF, need_le_slots F,
    fun j => (slots_le_level F j).trans (Nat.le_succ _)⟩

end Networks.MatrixPrint

#print axioms Networks.MatrixPrint.printStage_prim
#print axioms Networks.MatrixPrint.stageTicks_comp
#print axioms Networks.MatrixPrint.lossRow_mem
#print axioms Networks.MatrixPrint.execute_before_test
#print axioms Networks.MatrixPrint.exists_schedule
#print axioms Networks.MatrixPrint.evalRow_questionRow
