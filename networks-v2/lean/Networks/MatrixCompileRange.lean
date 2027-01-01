import Networks.MatrixCompileRows

/-! Indexed iteration in ascending order, with the index available in a
counter and restored to zero at the end of the loop. -/

namespace Networks.MatrixCompile.Command

open Networks.MatrixProgram (Op)

variable {κ ι : Type} [DecidableEq κ]

def forIndices (count remaining index scratch : κ) (body : Command κ ι) : Command κ ι :=
  .seq (forLoop count remaining scratch (.seq body (.inc index))) (.clear index)

private theorem reverse_complement_range (m : ℕ) :
    (List.range m).reverse.map (fun r => m-(r+1)) = List.range m := by
  apply List.ext_getElem
  · simp
  · intro i hi _
    rw [List.getElem_map, List.getElem_reverse, List.getElem_range, List.getElem_range,
      List.length_range]
    simp at hi
    omega

/-- Print indexed data in ascending order. The body reads its index and has
a witness that it preserves all registers. The other counter used in the loop
tracks the number of iterations still to run. -/
theorem exec_forIndices {count remaining index scratch : κ}
    (hcr : count ≠ remaining) (hcs : count ≠ scratch) (hrs : remaining ≠ scratch)
    (hir : index ≠ remaining) (body : Command κ ι) (v : Values κ)
    (hr : v remaining = 0) (hi : v index = 0) (hs : v scratch = 0)
    (tape : ℕ → List (Op ι)) (B : ℕ)
    (hbody : ∀ i < v count, let w := setReg (setReg v index i) remaining (v count-(i+1))
      ∃ xs, Exec body w xs w ∧ xs.filter Op.active = tape i ∧ xs.length ≤ B) :
    ∃ xs, Exec (forIndices count remaining index scratch body) v xs v ∧
      xs.filter Op.active = (List.range (v count)).flatMap tape ∧
      xs.length ≤ v count * (B+8)+4 := by
  let m := v count
  let V (r : ℕ) := setReg (setReg v index (m-r)) remaining r
  have hstart : V m = setReg v remaining m := by
    simp [V, ← hi]
  have hend0 : V 0 = setReg v index m := by
    have hz : setReg v index m remaining = 0 := by simp [hir.symm, hr]
    simp only [V, Nat.sub_zero]
    rw [← hz, setReg_value]
  have hend : setReg (V 0) index 0 = v := by
    rw [hend0]
    funext j
    by_cases hj : j = index
    · subst j
      simp [hi]
    · simp [hj]
  have hindex : V 0 index = m := by rw [hend0, setReg_self]
  have hloop (r : ℕ) : ∃ xs, r < m →
      Exec (.seq body (.inc index)) (decrease (V (r+1)) remaining) xs (V r) ∧
      xs.filter Op.active = tape (m-(r+1)) ∧ xs.length ≤ B+1 := by
    by_cases h : r < m
    · have hlt : m-(r+1) < v count := by change m-(r+1) < m; omega
      obtain ⟨xs, he, ht, hb⟩ := hbody (m-(r+1)) hlt
      let w := setReg (setReg v index (m-(r+1))) remaining r
      have hw : w = decrease (V (r+1)) remaining := by
        funext j
        by_cases hj : j = remaining <;> simp [w, decrease, V, hj]
      have hnext : increase w index = V r := by
        funext j
        by_cases hj : j = index
        · subst j
          have ha : m-r = (m-(r+1))+1 := by omega
          simp [w, V, increase, hir, ha]
        · by_cases hk : j = remaining <;> simp [w, V, increase, hj, hk, hir.symm]
      have he' : Exec body w xs w := by
        have hsub : v count - (m-(r+1)+1) = r := by change m-(m-(r+1)+1) = r; omega
        simpa [w, hsub] using he
      refine ⟨xs ++ [.idle], fun _ => ⟨?_, ?_, by simpa using Nat.add_le_add_right hb 1⟩⟩
      · rw [← hw, ← hnext]
        exact he'.seq (Exec.inc _ _)
      · simp [ht, Op.active]
    · exact ⟨[], fun h' => (h h').elim⟩
  choose steps hsteps using hloop
  have he := exec_forLoop hcr hcs hrs (.seq body (.inc index)) v hr hs V steps hstart
    (by intro r _; simp [V]) (fun r h => (hsteps r h).1)
  have hc := exec_clear (ι := ι) index (V 0)
  rw [hend, hindex] at hc
  refine ⟨_, he.seq hc, ?_, ?_⟩
  · simp only [List.filter_append, List.filter_replicate, Op.active, Bool.false_eq_true,
      ite_false, List.nil_append, List.append_nil, loopTape_active]
    conv_rhs => rw [← reverse_complement_range m, List.flatMap_map]
    simp only [List.flatMap_def]
    congr 1
    apply List.map_congr_left
    intro r h
    exact (hsteps r (List.mem_range.mp (List.mem_reverse.mp h))).2.1
  · have hb := loopTape_length steps m (B+1) (fun r h => (hsteps r h).2.2)
    simp only [List.length_append, List.length_replicate]
    calc
      _ ≤ (5*m+2) + (m*(B+1+1)+1) + (m+1) := by gcongr
      _ = _ := by dsimp [m]; ring

end Networks.MatrixCompile.Command

#print axioms Networks.MatrixCompile.Command.exec_forIndices
