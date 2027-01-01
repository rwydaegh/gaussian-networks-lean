import Networks.MatrixCompileArithmetic

/-! A filtered output tape determines the exact rows tested by the clock.
The ticks used solely for counter computation do not affect that list. -/

namespace Networks.MatrixCompile

open Networks.MatrixProgram

variable {ι : Type}

abbrev SignedRow (ι : Type) := List (Bool × List ι)

def rowCode (r : SignedRow ι) : List (Op ι) :=
  r.flatMap termScript ++ [.clear]

def rowCodes (rows : List (SignedRow ι)) : List (Op ι) :=
  rows.flatMap rowCode

private theorem not_mem_clear (r : SignedRow ι) : .clear ∉ r.flatMap termScript := by
  intro h
  obtain ⟨term, _, ht⟩ := List.mem_flatMap.mp h
  simp [termScript] at ht

private theorem rowCodes_cons (r : SignedRow ι) (rows : List (SignedRow ι)) :
    rowCodes (r::rows) = r.flatMap termScript ++ .clear :: rowCodes rows := by
  simp [rowCodes, rowCode, List.append_assoc]

private theorem rowCodes_marker (rows : List (SignedRow ι)) :
    ∃ ys, .clear :: rowCodes rows = ys ++ [.clear] := by
  induction rows with
  | nil => exact ⟨[], rfl⟩
  | cons r rows ih =>
    obtain ⟨ys, hy⟩ := ih
    refine ⟨(.clear :: r.flatMap termScript) ++ ys, ?_⟩
    rw [rowCodes_cons]
    change (.clear :: r.flatMap termScript) ++ (.clear :: rowCodes rows) = _
    rw [hy, List.append_assoc]

private theorem rowCodes_complete {rows : List (SignedRow ι)} {r : SignedRow ι} (h : r ∈ rows) :
    ∃ pre post, rowCodes rows = pre ++ .clear :: post ∧
      ∃ ys, .clear :: pre = ys ++ .clear :: r.flatMap termScript := by
  obtain ⟨left, right, rfl⟩ := List.append_of_mem h
  refine ⟨rowCodes left ++ r.flatMap termScript, rowCodes right, ?_, ?_⟩
  · simp [rowCodes, rowCode, List.append_assoc]
  · obtain ⟨ys, hy⟩ := rowCodes_marker left
    refine ⟨ys, ?_⟩
    change (.clear :: rowCodes left) ++ r.flatMap termScript = _
    rw [hy, List.append_assoc]
    rfl

private theorem rowCodes_sound {rows : List (SignedRow ι)} {pre post : List (Op ι)}
    (h : rowCodes rows = pre ++ .clear :: post) :
    ∃ r ∈ rows, ∃ ys, .clear :: pre = ys ++ .clear :: r.flatMap termScript := by
  induction rows generalizing pre post with
  | nil => simp [rowCodes] at h
  | cons r rows ih =>
    rw [rowCodes_cons] at h
    rcases List.append_eq_append_iff.mp h with ⟨extra, hp, hn⟩ | ⟨extra, hp, hn⟩
    · cases extra with
      | nil =>
        exact ⟨r, by simp, [], by simpa using congrArg (List.cons Op.clear) hp⟩
      | cons c extra =>
        simp only [List.cons_append, List.cons.injEq] at hn
        obtain ⟨s, hs, ys, hys⟩ := ih hn.2
        refine ⟨s, List.mem_cons_of_mem _ hs, (.clear :: r.flatMap termScript) ++ ys, ?_⟩
        rw [hp, ← hn.1]
        change (.clear :: r.flatMap termScript) ++ (.clear :: extra) = _
        rw [hys, List.append_assoc]
    · cases extra with
      | nil =>
        exact ⟨r, by simp, [], by simpa using (congrArg (List.cons Op.clear) hp).symm⟩
      | cons c extra =>
        simp only [List.cons_append, List.cons.injEq] at hn
        rw [← hn.1] at hp
        exact (not_mem_clear r (by rw [hp]; simp)).elim

private theorem split_filter_clear {xs pre post : List (Op ι)}
    (h : xs.filter Op.active = pre ++ .clear :: post) :
    ∃ left right, xs = left ++ .clear :: right ∧
      left.filter Op.active = pre ∧ right.filter Op.active = post := by
  induction xs generalizing pre with
  | nil => simp at h
  | cons op xs ih =>
    cases ha : op.active
    · have h' : xs.filter Op.active = pre ++ .clear :: post := by simpa [ha] using h
      obtain ⟨left, right, hx, hl, hr⟩ := ih h'
      exact ⟨op::left, right, by simp [hx], by simp [ha, hl], hr⟩
    · cases pre with
      | nil =>
        have h' : op = .clear ∧ xs.filter Op.active = post := by simpa [ha] using h
        exact ⟨[], xs, by simp [h'.1], rfl, h'.2⟩
      | cons p pre =>
        have h' : op = p ∧ xs.filter Op.active = pre ++ .clear :: post := by
          simpa [ha] using h
        obtain ⟨left, right, hx, hl, hr⟩ := ih h'.2
        have he := h'.1
        subst p
        exact ⟨op::left, right, by simp [hx], by simp [ha, hl], hr⟩

private theorem tape_eq_take {op : ℕ → Op ι} {xs : List (Op ι)}
    (hread : ∀ i (hi : i < xs.length), op i = xs[i]) {t : ℕ} (ht : t ≤ xs.length) :
    tape op t = .clear :: (xs.take t).filter Op.active := by
  have hm : (List.range t).map op = xs.take t := by
    apply List.ext_getElem
    · simp [Nat.min_eq_left ht]
    · intro i hleft hright
      have hi : i < xs.length := by simpa using (lt_of_lt_of_le hleft (by simpa using ht))
      rw [List.getElem_map, List.getElem_range, List.getElem_take, hread i hi]
  simp [tape, hm, List.filter_cons, Op.active]

/-- Every row printed on the active tape is tested, and every test before
the end of the run belongs to one of the specified rows. -/
theorem tests_of_tape {op : ℕ → Op ι} {xs : List (Op ι)} {rows : List (SignedRow ι)}
    (hread : ∀ i (hi : i < xs.length), op i = xs[i])
    (hactive : xs.filter Op.active = rowCodes rows) :
    (∀ r ∈ rows, ∃ t < xs.length, Emits op t r) ∧
      (∀ t < xs.length, op t = .clear → ∃ r ∈ rows, Emits op t r) := by
  constructor
  · intro r hr
    obtain ⟨pre, post, hpre, ys, hy⟩ := rowCodes_complete hr
    obtain ⟨left, right, hxs, hl, _⟩ := split_filter_clear (hactive.trans hpre)
    have ht : left.length < xs.length := by rw [hxs]; simp
    refine ⟨left.length, ht, ?_, ys, ?_⟩
    · exact (hread _ ht).trans (List.getElem_of_append hxs rfl)
    · rw [tape_eq_take hread ht.le]
      have htake : xs.take left.length = left := by
        rw [hxs]
        simp
      rwa [htake, hl]
  · intro t ht htest
    have hraw : xs = xs.take t ++ .clear :: xs.drop (t+1) := by
      conv_lhs => rw [← List.take_append_drop t xs]
      rw [List.drop_eq_getElem_cons ht, ← hread t ht, htest]
    have hsplit : rowCodes rows = (xs.take t).filter Op.active ++ .clear ::
        (xs.drop (t+1)).filter Op.active := by
      rw [← hactive]
      conv_lhs => rw [hraw]
      simp [List.filter_cons, Op.active]
    obtain ⟨r, hr, ys, hy⟩ := rowCodes_sound hsplit
    exact ⟨r, hr, htest, ys, (tape_eq_take hread ht.le).trans hy⟩

variable {κ : Type} [DecidableEq κ]

/-- Compiled semantic execution and a filtered tape description give row
coverage and exact soundness of every clear instruction. -/
theorem Command.Exec.compile_tests {c : Command κ ι} {input : κ} {n : ℕ}
    {xs : List (Op ι)} {w : Command.Values κ} {rows : List (SignedRow ι)}
    (h : c.Exec ((c.compile input).inputValue n) xs w)
    (hactive : xs.filter Op.active = rowCodes rows) :
    (∀ r ∈ rows, ∃ t < xs.length, Emits ((c.compile input).output n) t r) ∧
      (∀ t < xs.length, (c.compile input).output n t = .clear →
        ∃ r ∈ rows, Emits ((c.compile input).output n) t r) :=
  tests_of_tape h.compile_run.2.1 hactive

/-- A fixed structured program with polynomially bounded semantic traces
gives one controller and periods for all levels. The clock tests exactly
the specified rows, including when a row is empty or appears more than
once in the list. -/
theorem Command.exists_clock (c : Command κ ι) (input : κ) (rows : ℕ → List (SignedRow ι))
    (C k : ℕ)
    (hprinter : ∀ n, ∃ xs w, c.Exec ((c.compile input).inputValue n) xs w ∧
      xs.filter Op.active = rowCodes (rows n) ∧ xs.length ≤ C * (n+2)^k) :
    ∃ (L : ℕ) (hL : 0 < L), ∀ n, (c.compile input).Fits n (period L n) ∧
       (∀ r ∈ rows n, ∃ t < period L n - 1, Emits ((c.compile input).path hL n).script t r) ∧
       (∀ t < period L n - 1, ((c.compile input).path hL n).script t = .clear →
         ∃ r ∈ rows n, Emits ((c.compile input).path hL n).script t r) := by
  choose xs w he htape hlen using hprinter
  let p := c.compile input
  have hstop (n : ℕ) : p.Stops n (xs n).length := (he n).compile_run.1
  obtain ⟨L, hL, hbud⟩ := p.exists_period_for_polynomial_stop
    (fun n => (xs n).length) hstop C k hlen
  refine ⟨L, hL, fun n => ?_⟩
  have htests := (he n).compile_tests (htape n)
  have htime := (hbud n).1
  refine ⟨(hbud n).2, ?_, ?_⟩
  · intro r hr
    obtain ⟨s, hs, hsOut⟩ := htests.1 r hr
    exact ⟨n+1+s, by omega, (p.path_emits_iff hL n s r).mpr hsOut⟩
  · intro t _ htest
    have hgt : n < t := by
      by_contra ht
      rw [p.path_script_init hL (by omega)] at htest
      contradiction
    let s := t - (n+1)
    have hsep : t = n+1+s := by dsimp [s]; omega
    rw [hsep, p.path_script_run hL] at htest
    have hlt : s < (xs n).length := by
      by_contra hs
      rw [p.output_idle_of_stop (hstop n) (by omega)] at htest
      contradiction
    obtain ⟨r, hr, hrow⟩ := htests.2 s hlt htest
    rw [hsep]
    exact ⟨r, hr, (p.path_emits_iff hL n s r).mpr hrow⟩


end Networks.MatrixCompile

#print axioms Networks.MatrixCompile.tests_of_tape
#print axioms Networks.MatrixCompile.Command.Exec.compile_tests
#print axioms Networks.MatrixCompile.Command.exists_clock
