import Networks.SeedExprCompile

/-! Load a finite family of arithmetic expressions into temporary counters.
All expressions read the same source registers and share one scratch area.
The body sees the complete family, and the cleanup restores the initial values. -/

namespace Networks.LoopPrinter

open MatrixCompile MatrixCompile.Command
open MatrixProgram (Op)
open SeedArith (Expr)

variable {α β κ ι : Type}

private def bindList (dst : β → κ) (load : β → Command κ ι)
    (body : Command κ ι) : List β → Command κ ι
  | [] => body
  | i :: is => .seq (load i) (.seq (bindList dst load body is) (clear (dst i)))

private theorem exec_bindList [DecidableEq κ]
    (dst : β → κ) (load : β → Command κ ι) (body : Command κ ι)
    (hd : Function.Injective dst) (a cost : β → ℕ) (P : Values κ → Prop)
    (hset : ∀ w i x, P w → P (setReg w (dst i) x))
    (hload : ∀ i w, P w → w (dst i) = 0 →
      ∃ t, Exec (load i) w (List.replicate t .idle) (setReg w (dst i) (a i)) ∧
        t + a i + 1 ≤ cost i)
    (B : ℕ) (tape : List (Op ι))
    (hbody : ∀ w, (∀ i, w (dst i) = a i) → P w →
      ∃ xs, Exec body w xs w ∧ xs.filter Op.active = tape ∧ xs.length ≤ B)
    (is : List β) (hn : is.Nodup) (v : Values κ) (hp : P v)
    (hz : ∀ i ∈ is, v (dst i) = 0) (ha : ∀ i ∉ is, v (dst i) = a i) :
    ∃ xs, Exec (bindList dst load body is) v xs v ∧ xs.filter Op.active = tape ∧
      xs.length ≤ (is.map cost).sum + B := by
  induction is generalizing v with
  | nil =>
    simpa only [bindList, List.map_nil, List.sum_nil, Nat.zero_add] using
      hbody v (fun i => ha i (by simp)) hp
  | cons i is ih =>
    obtain ⟨hni, hns⟩ := List.nodup_cons.mp hn
    obtain ⟨t, he, ht⟩ := hload i v hp (hz i List.mem_cons_self)
    let w := setReg v (dst i) (a i)
    have hw : w (dst i) = a i := setReg_self _ _ _
    have hz' : ∀ j ∈ is, w (dst j) = 0 := by
      intro j hj
      have hji : dst j ≠ dst i := fun h => hni ((hd h) ▸ hj)
      exact (setReg_other _ hji _).trans (hz j (List.mem_cons_of_mem _ hj))
    have ha' : ∀ j ∉ is, w (dst j) = a j := by
      intro j hj
      by_cases h : j = i
      · subst j
        exact hw
      · exact (setReg_other _ (fun heq => h (hd heq)) _).trans (ha j (by simp [h, hj]))
    obtain ⟨xs, hx, hf, hb⟩ := ih hns w (hset v i (a i) hp) hz' ha'
    have hrestore : setReg w (dst i) 0 = v := by
      funext j
      by_cases h : j = dst i
      · subst j
        rw [setReg_self, hz i List.mem_cons_self]
      · simp [w, h]
    have hc := exec_clear (ι := ι) (dst i) w
    rw [hrestore, hw] at hc
    refine ⟨_, he.seq (hx.seq hc), ?_, ?_⟩
    · simp [List.filter_append, hf, Op.active]
    · simp only [List.length_append, List.length_replicate, List.map_cons, List.sum_cons]
      omega

open SeedExprCompile

private theorem poly_sum (cost : β → ℕ → ℕ) (h : ∀ j, PolynomialBound (cost j)) (is : List β) :
    PolynomialBound (fun M => (is.map fun i => cost i M).sum) := by
  induction is with
  | nil => exact ⟨0, 0, fun _ => by simp⟩
  | cons i is ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h i).add ih

private def extend {N : ℕ} (f : Fin N → κ) (d : κ) (i : ℕ) : κ :=
  if hi : i < N then f ⟨i, hi⟩ else d

private theorem ready_extend {N s : ℕ} (hs : s ≤ N)
    (src : α → κ) (dst : κ) (work : Fin N → κ) (v : Values κ)
    (hw : Function.Injective work) (hsd : ∀ i, src i ≠ dst)
    (hsw : ∀ i j, src i ≠ work j) (hdw : ∀ i, dst ≠ work i) (hzw : ∀ i, v (work i) = 0) :
    Ready src dst (extend work dst) s v where
  source_dst := hsd
  work_inj := by
    intro i j hi hj he
    rw [extend, dite_eq_left (hi.trans_le hs), extend, dite_eq_left (hj.trans_le hs)] at he
    exact congrArg Fin.val (hw he)
  work_dst := by
    intro i hi
    rw [extend, dite_eq_left (hi.trans_le hs)]
    exact (hdw _).symm
  source_work := by
    intro i j hj
    rw [extend, dite_eq_left (hj.trans_le hs)]
    exact hsw i _
  work_zero := by
    intro i hi
    rw [extend, dite_eq_left (hi.trans_le hs)]
    exact hzw _

variable [Fintype β]

/-- Scratch space is reused from one expression to the next. -/
def workSize (e : β → Expr α) : ℕ :=
  Finset.univ.sup fun i => scratchCount (e i)

private theorem scratch_le (e : β → Expr α) (i : β) :
    scratchCount (e i) ≤ workSize e :=
  Finset.le_sup (f := fun j => scratchCount (e j)) (Finset.mem_univ i)

/-- Bind each temporary address, execute the body, then clear the addresses in reverse order. -/
noncomputable def bind (e : β → Expr α) (src : α → κ) (dst : β → κ)
    (work : Fin (workSize e) → κ) (body : Command κ ι) : Command κ ι :=
  bindList dst (fun i => assign src (dst i) (extend work (dst i)) (e i)) body Finset.univ.toList

/-- Count both expression evaluation and the cost of clearing the result. -/
noncomputable def bindTime (e : β → Expr α) (M : ℕ) : ℕ :=
  (Finset.univ.toList.map fun i => timeBound (e i) M + valueBound (e i) M + 1).sum

theorem bindTime_polynomial (e : β → Expr α) :
    ∃ C d : ℕ, ∀ M, bindTime e M ≤ C * (M+1)^d :=
  poly_sum (fun i M => timeBound (e i) M + valueBound (e i) M + 1)
    (fun i => ((timeBound_polynomial (e i)).add (valueBound_polynomial (e i))).add
      (PolynomialBound.const 1)) Finset.univ.toList

/-- The body sees all temporary addresses at once. All registers are restored on exit. -/
theorem exec_bind [DecidableEq κ]
    (e : β → Expr α) (src : α → κ) (dst : β → κ)
    (work : Fin (workSize e) → κ) (body : Command κ ι)
    (v : Values κ) (M B : ℕ) (tape : List (Op ι))
    (hd : Function.Injective dst) (hw : Function.Injective work)
    (hsd : ∀ i j, src i ≠ dst j) (hsw : ∀ i j, src i ≠ work j)
    (hdw : ∀ i j, dst i ≠ work j)
    (hzd : ∀ i, v (dst i) = 0) (hzw : ∀ i, v (work i) = 0)
    (hs : ∀ i, v (src i) ≤ M)
    (hbody : ∀ w : Values κ, (∀ i, w (dst i) = (e i).eval (v ∘ src)) →
      (∀ r, (∀ i, r ≠ dst i) → w r = v r) →
      ∃ xs, Exec body w xs w ∧ xs.filter Op.active = tape ∧ xs.length ≤ B) :
    ∃ xs, Exec (bind e src dst work body) v xs v ∧
      xs.filter Op.active = tape ∧ xs.length ≤ bindTime e M + B := by
  let P (w : Values κ) := ∀ r, (∀ i, r ≠ dst i) → w r = v r
  let a (i : β) := (e i).eval (v ∘ src)
  let cost (i : β) := timeBound (e i) M + valueBound (e i) M + 1
  let load (i : β) : Command κ ι := assign src (dst i) (extend work (dst i)) (e i)
  refine exec_bindList dst load body hd a cost P ?_ ?_ B tape hbody Finset.univ.toList
    (Finset.nodup_toList _) v (fun _ _ => rfl) (fun i _ => hzd i) (by simp)
  · intro w i x hp r hr
    exact (setReg_other w (hr i) x).trans (hp r hr)
  · intro i w hp hz
    have hsrc : w ∘ src = v ∘ src := funext fun j => hp (src j) (hsd j)
    have hwork (j) : w (work j) = 0 :=
      (hp (work j) (fun k => (hdw k j).symm)).trans (hzw j)
    have hr := ready_extend (scratch_le e i) src (dst i) work w hw
      (fun j => hsd j i) hsw (hdw i) hwork
    obtain ⟨t, he, ht⟩ := exec_assign (σ := ι) src (dst i) (extend work (dst i)) (e i) w hr M
      (by rw [hz]; exact Nat.zero_le _)
      (fun j => (hp (src j) (hsd j)).trans_le (hs j))
    rw [hsrc] at he
    exact ⟨t, he, Nat.add_le_add_right
      (Nat.add_le_add ht (eval_le_valueBound (e i) (v ∘ src) M hs)) 1⟩

end Networks.LoopPrinter

#print axioms Networks.LoopPrinter.exec_bind
#print axioms Networks.LoopPrinter.bindTime_polynomial
