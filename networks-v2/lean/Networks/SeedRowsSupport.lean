import Networks.SeedRows

/-! Syntactic support of a printed row. Repeated occurrences of a slot count once. -/

namespace Networks.SeedRows

open Networks.SeedCircuit
open Networks.SeedRows.Polynomial

private def UsesOnly {ι : Type*} (p : Polynomial ι) (slots : List ι) : Prop :=
  ∀ t ∈ p, ∀ i ∈ t.2, i ∈ slots

namespace UsesOnly

variable {ι : Type*} {p q : Polynomial ι} {slots : List ι}

theorem one : UsesOnly (Polynomial.one : Polynomial ι) slots := by
  simp [UsesOnly, Polynomial.one]

theorem letter {i : ι} (hi : i ∈ slots) : UsesOnly (Polynomial.letter i) slots := by
  simpa [UsesOnly, Polynomial.letter] using hi

theorem append (hp : UsesOnly p slots) (hq : UsesOnly q slots) : UsesOnly (p ++ q) slots := by
  intro t ht i hi
  rcases List.mem_append.mp ht with ht | ht
  · exact hp t ht i hi
  · exact hq t ht i hi

theorem neg (hp : UsesOnly p slots) : UsesOnly p.neg slots := by
  intro t ht i hi
  rcases List.mem_map.mp ht with ⟨a, ha, rfl⟩
  exact hp a ha i hi

theorem sub (hp : UsesOnly p slots) (hq : UsesOnly q slots) : UsesOnly (p.sub q) slots :=
  hp.append hq.neg

theorem mul (hp : UsesOnly p slots) (hq : UsesOnly q slots) : UsesOnly (p.mul q) slots := by
  intro t ht i hi
  rcases List.mem_flatMap.mp ht with ⟨a, ha, ht⟩
  rcases List.mem_map.mp ht with ⟨b, hb, rfl⟩
  rcases List.mem_append.mp hi with hi | hi
  · exact hq b hb i hi
  · exact hp a ha i hi

theorem comm (hp : UsesOnly p slots) (hq : UsesOnly q slots) : UsesOnly (commutator p q) slots :=
  (hp.mul hq).sub (hq.mul hp)

theorem choice (hp : UsesOnly p slots) (b : Bool) :
    UsesOnly (if b then p else Polynomial.one.sub p) slots := by
  cases b
  · exact one.sub hp
  · exact hp

theorem signed (hp : UsesOnly p slots) (b : Bool) : UsesOnly (if b then p.neg else p) slots := by
  cases b
  · exact hp
  · exact hp.neg

theorem reflection {i : ι} (hi : i ∈ slots) :
    UsesOnly (Polynomial.one.sub (Polynomial.letter i ++ Polynomial.letter i)) slots :=
  one.sub ((letter hi).append (letter hi))

theorem card_le [DecidableEq ι] (hp : UsesOnly p slots) :
    (p.flatMap Prod.snd).toFinset.card ≤ slots.length := by
  refine (Finset.card_le_card ?_).trans (List.toFinset_card_le slots)
  intro i hi
  simp only [List.mem_toFinset, List.mem_flatMap] at hi
  obtain ⟨t, ht, hit⟩ := hi
  exact List.mem_toFinset.mpr (hp t ht i hit)

end UsesOnly

private theorem commRow_support (m : ℕ) {w : ℕ} (l : ℕ) (i j : Fin w) :
    ((commRow m l i j).flatMap Prod.snd).toFinset.card ≤ 4 := by
  let slots := [wireSlot m l i, wireSlot m l j]
  have hi : wireSlot m l i ∈ slots := by simp [slots]
  have hj : wireSlot m l j ∈ slots := by simp [slots]
  exact ((UsesOnly.letter hi).comm (UsesOnly.letter hj)).card_le.trans (by change 2 ≤ 4; decide)

private theorem signRow_support (m : ℕ) {w l : ℕ} (row : Candidate w l) (t : Fin 4) :
    ((signRow m row t).flatMap Prod.snd).toFinset.card ≤ 4 := by
  let slots := [signSlot m w row.i, signSlot m w row.j, signSlot m w row.k, wireSlot m l row.out]
  have ha := UsesOnly.reflection (show signSlot m w row.i ∈ slots by simp [slots])
  have hb := UsesOnly.reflection (show signSlot m w row.j ∈ slots by simp [slots])
  have hc := UsesOnly.reflection (show signSlot m w row.k ∈ slots by simp [slots])
  have ho := UsesOnly.letter (show wireSlot m l row.out ∈ slots by simp [slots])
  have hs : UsesOnly (signRow m row t) slots := by
    fin_cases t
    · exact ((ha.mul hb).sub (hc.signed row.negative)).mul ho
    · exact (ha.comm hb).mul ho
    · exact (ha.comm hc).mul ho
    · exact (hb.comm hc).mul ho
  exact hs.card_le

private theorem wirePoly_uses {m : ℕ} (C : Circuit m) (l : ℕ) {j : ℕ} (hj : j < C.n)
    {slots : List (Slots m C.n l)} (h : wireSlot m l ⟨j, hj⟩ ∈ slots) :
    UsesOnly (if h : j < C.n then Polynomial.letter (wireSlot m l ⟨j, h⟩) else []) slots := by
  rw [dite_eq_left hj]
  exact UsesOnly.letter h

private theorem gateRow_support {m : ℕ} (C : Circuit m) (l : ℕ) (i : Fin C.n) (b c : Bool) :
    ((gateRow C l i b c).flatMap Prod.snd).toFinset.card ≤ 4 := by
  unfold gateRow
  cases h : C.gate i with
  | input pin =>
    let slots := [wireSlot m l i, pinSlot C.n l pin]
    have ho := UsesOnly.letter (show wireSlot m l i ∈ slots by simp [slots])
    have hp := UsesOnly.letter (show pinSlot C.n l pin ∈ slots by simp [slots])
    exact (ho.sub hp).card_le.trans (by change 2 ≤ 4; decide)
  | const d =>
    let slots := [wireSlot m l i]
    have ho := UsesOnly.letter (show wireSlot m l i ∈ slots by simp [slots])
    exact (ho.choice (!d)).card_le.trans (by change 1 ≤ 4; decide)
  | unary f a =>
    have ha : a < C.n := (C.ordered i a (by simp [h, Gate.parents])).trans i.isLt
    let slots := [wireSlot m l i, wireSlot m l ⟨a, ha⟩]
    have ho := UsesOnly.letter (show wireSlot m l i ∈ slots by simp [slots])
    have hp := wirePoly_uses C l ha (show wireSlot m l ⟨a, ha⟩ ∈ slots by simp [slots])
    exact ((ho.choice (!(f b))).mul (hp.choice b)).card_le.trans (by change 2 ≤ 4; decide)
  | binary f a d =>
    have ha : a < C.n := (C.ordered i a (by simp [h, Gate.parents])).trans i.isLt
    have hd : d < C.n := (C.ordered i d (by simp [h, Gate.parents])).trans i.isLt
    let slots := [wireSlot m l i, wireSlot m l ⟨a, ha⟩, wireSlot m l ⟨d, hd⟩]
    have ho := UsesOnly.letter (show wireSlot m l i ∈ slots by simp [slots])
    have hp := wirePoly_uses C l ha (show wireSlot m l ⟨a, ha⟩ ∈ slots by simp [slots])
    have hq := wirePoly_uses C l hd (show wireSlot m l ⟨d, hd⟩ ∈ slots by simp [slots])
    exact ((ho.choice (!(f b c))).mul ((hp.choice b).mul (hq.choice c))).card_le.trans (by change 3 ≤ 4; decide)

/-- Every compiler row involves at most four distinct projection slots. -/
theorem row_support_le {m : ℕ} (C : Circuit m) (l : ℕ) (rows : List (Candidate C.n l))
    {p : Polynomial (Slots m C.n l)} (hp : p ∈ (compile C l rows).rows) :
    (p.flatMap Prod.snd).toFinset.card ≤ 4 := by
  rcases (mem_rows_iff C l rows p).mp hp with ⟨i, j, rfl⟩ | ⟨i, b, c, rfl⟩ | ⟨row, _, t, rfl⟩
  · exact commRow_support m l i j
  · exact gateRow_support C l i b c
  · exact signRow_support m row t

/-- Rename the variable slots while retaining every term and its word order. -/
def rename {ι κ : Type*} (f : ι → κ) (p : Polynomial ι) : Polynomial κ :=
  p.map fun t => (t.1, t.2.map f)

private def fixedWords {α : Type*} (alphabet : List α) : ℕ → List (List α)
  | 0 => [[]]
  | k + 1 => alphabet.flatMap fun a => (fixedWords alphabet k).map (List.cons a)

private def boundedWords {α : Type*} (alphabet : List α) (lim : ℕ) : List (List α) :=
  (List.range (lim + 1)).flatMap (fixedWords alphabet)

private theorem mem_fixedWords {α : Type*} (alphabet word : List α)
    (h : ∀ a ∈ word, a ∈ alphabet) : word ∈ fixedWords alphabet word.length := by
  induction word with
  | nil => simp [fixedWords]
  | cons a word ih =>
    change a :: word ∈ alphabet.flatMap (fun x => (fixedWords alphabet word.length).map (List.cons x))
    exact List.mem_flatMap.mpr ⟨a, h a List.mem_cons_self, List.mem_map.mpr
      ⟨word, ih (fun x hx => h x (List.mem_cons_of_mem _ hx)), rfl⟩⟩

private theorem mem_boundedWords {α : Type*} (alphabet word : List α) {lim : ℕ}
    (hlen : word.length ≤ lim) (h : ∀ a ∈ word, a ∈ alphabet) :
    word ∈ boundedWords alphabet lim :=
  List.mem_flatMap.mpr ⟨word.length, List.mem_range.mpr (by omega), mem_fixedWords alphabet word h⟩

private def formatTerms : List (Bool × List (Fin 4)) :=
  [false, true].flatMap fun b => (boundedWords (List.finRange 4) 3).map (fun word => (b, word))

/-- A fixed catalogue covering all compiler rows after renaming their variables. -/
def formatCatalogue : List (Polynomial (Fin 4)) := boundedWords formatTerms 18

private theorem mem_formatCatalogue {p : Polynomial (Fin 4)} (hp : Bounded p 18 3) :
    p ∈ formatCatalogue := by
  apply mem_boundedWords formatTerms p hp.1
  intro t ht
  rcases t with ⟨b, word⟩
  have hb : b ∈ [false, true] := by cases b <;> simp
  exact List.mem_flatMap.mpr ⟨b, hb, List.mem_map.mpr
    ⟨word, mem_boundedWords _ _ (hp.2 (b, word) ht) (fun a _ => List.mem_finRange a), rfl⟩⟩

private theorem length_flatMap_le {α β : Type*} (xs : List α) (f : α → List β) {k : ℕ}
    (h : ∀ a ∈ xs, (f a).length ≤ k) : (xs.flatMap f).length ≤ xs.length * k := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a List.mem_cons_self
    have hrs := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simpa [Nat.add_mul, Nat.add_comm] using Nat.add_le_add ha hrs

private theorem fixedWords_length {α : Type*} (alphabet : List α) (k : ℕ) :
    (fixedWords alphabet k).length = alphabet.length ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [fixedWords, List.length_flatMap, ih, Nat.pow_succ']

private theorem boundedWords_length_le {α : Type*} (alphabet : List α) (lim : ℕ)
    (hpos : 0 < alphabet.length) :
    (boundedWords alphabet lim).length ≤ (lim + 1) * alphabet.length ^ lim := by
  unfold boundedWords
  have h := length_flatMap_le (List.range (lim + 1)) (fixedWords alphabet) (k := alphabet.length ^ lim)
    (fun k hk => by
      rw [fixedWords_length]
      exact Nat.pow_le_pow_right hpos (by have := List.mem_range.mp hk; omega))
  simpa using h

private theorem formatTerms_length : formatTerms.length = 170 := by
  have hr : List.range (3 + 1) = [0, 1, 2, 3] := rfl
  simp only [formatTerms, boundedWords, List.length_flatMap, List.length_map, fixedWords_length,
    List.length_finRange, hr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  decide

/-- There are 170 signed words over four labels of length at most three. A row is
an ordered list of at most 18 such words. -/
theorem formatCatalogue_length_le : formatCatalogue.length ≤ 19 * 170 ^ 18 := by
  have hpos : 0 < formatTerms.length := by rw [formatTerms_length]; decide
  simpa [formatCatalogue, formatTerms_length] using boundedWords_length_le formatTerms 18 hpos

private theorem rename_bounded {ι κ : Type*} (f : ι → κ) {p : Polynomial ι} {t d : ℕ}
    (h : Bounded p t d) : Bounded (rename f p) t d := by
  refine ⟨by simpa [rename] using h.1, ?_⟩
  intro a ha
  rw [rename] at ha
  obtain ⟨original, hmem, rfl⟩ := List.mem_map.mp ha
  simpa using h.2 original hmem

/-- Each row is a substitution instance of a format in the fixed catalogue. -/
theorem row_format {m : ℕ} (C : Circuit m) (l : ℕ) (rows : List (Candidate C.n l))
    {p : Polynomial (Slots m C.n l)} (hp : p ∈ (compile C l rows).rows) :
    ∃ (q : Polynomial (Fin 4)) (σ : Fin 4 → Slots m C.n l),
      q ∈ formatCatalogue ∧ rename σ q = p := by
  classical
  let slots := (p.flatMap Prod.snd).toFinset
  have hs : Fintype.card ↥slots ≤ 4 := by
    rw [Fintype.card_coe]
    exact row_support_le C l rows hp
  let e : ↥slots ↪ Fin 4 := (Fintype.equivFin ↥slots).toEmbedding.trans (Fin.castLEEmb hs)
  let code : Slots m C.n l → Fin 4 := fun i => if h : i ∈ slots then e ⟨i, h⟩ else 0
  let decode : Fin 4 → Slots m C.n l := fun j =>
    if h : ∃ i : ↥slots, e i = j then (Classical.choose h).val else 0
  have hInv (i : Slots m C.n l) (hi : i ∈ slots) : decode (code i) = i := by
    have h : ∃ j : ↥slots, e j = e ⟨i, hi⟩ := ⟨⟨i, hi⟩, rfl⟩
    simp only [code, decode, dite_eq_left hi, dite_eq_left h]
    exact congrArg Subtype.val (e.injective (Classical.choose_spec h))
  refine ⟨rename code p, decode, mem_formatCatalogue (rename_bounded code (row_bounded C l rows hp)), ?_⟩
  simp only [rename, List.map_map]
  calc
    _ = p.map id := by
      apply List.map_congr_left
      intro t ht
      change (t.1, (t.2.map code).map decode) = t
      have ht' : (t.2.map code).map decode = t.2.map id := by
        rw [List.map_map]
        apply List.map_congr_left
        intro i hi
        exact hInv i (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨t, ht, hi⟩))
      rw [ht', List.map_id]
    _ = p := List.map_id _

end Networks.SeedRows
