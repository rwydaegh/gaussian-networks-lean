import Networks.MatrixCompileCommands

/-! Arithmetic and bounded loops for the printer. Their traces count the unit
instructions executed by the fixed controller. -/

namespace Networks.MatrixCompile.Command

open Networks.MatrixProgram (Op)

variable {κ ι : Type} [DecidableEq κ]

def setReg (v : Values κ) (i : κ) (x : ℕ) : Values κ :=
  fun j => if j = i then x else v j

@[simp] theorem setReg_self (v : Values κ) (i : κ) (x : ℕ) : setReg v i x i = x := by
  simp [setReg]

@[simp] theorem setReg_other (v : Values κ) {i j : κ} (h : j ≠ i) (x : ℕ) :
    setReg v i x j = v j := by simp [setReg, h]

/-- Tape of a loop indexed by its decreasing natural counter. -/
def loopTape (ticks : ℕ → List (Op ι)) : ℕ → List (Op ι)
  | 0 => [.idle]
  | r+1 => .idle :: (ticks r ++ loopTape ticks r)

theorem exec_loop (i : κ) (body : Command κ ι) (V : ℕ → Values κ)
    (ticks : ℕ → List (Op ι)) (r : ℕ) (hv : ∀ s ≤ r, V s i = s)
    (hbody : ∀ s < r, Exec body (decrease (V (s+1)) i) (ticks s) (V s)) :
    Exec (.whileDec i body) (V r) (loopTape ticks r) (V 0) := by
  induction r with
  | zero => exact Exec.whileZero (hv 0 le_rfl)
  | succ r ih =>
    refine Exec.whilePos ?_ (hbody r (by omega)) (ih (fun s hs => hv s (by omega))
      (fun s hs => hbody s (by omega)))
    rw [hv (r+1) le_rfl]
    omega

theorem loopTape_length (ticks : ℕ → List (Op ι)) (r B : ℕ)
    (h : ∀ s < r, (ticks s).length ≤ B) :
    (loopTape ticks r).length ≤ r * (B+1)+1 := by
  induction r with
  | zero => simp [loopTape]
  | succ r ih =>
    have hb := h r (by omega)
    have hl := ih (fun s hs => h s (by omega))
    simp only [loopTape, List.length_cons, List.length_append, Nat.succ_mul]
    omega

theorem loopTape_active (ticks : ℕ → List (Op ι)) (r : ℕ) :
    (loopTape ticks r).filter Op.active =
      (List.range r).reverse.flatMap (fun s => (ticks s).filter Op.active) := by
  induction r with
  | zero => simp [loopTape, Op.active]
  | succ r ih =>
    simp [loopTape, Op.active, List.filter_append, ih, List.range_succ,
      List.reverse_append]

private theorem loopTape_replicate (B r : ℕ) :
    loopTape (ι := ι) (fun _ => List.replicate B .idle) r =
      List.replicate (r * (B+1)+1) .idle := by
  induction r with
  | zero => simp [loopTape]
  | succ r ih =>
    rw [loopTape, ih, ← List.replicate_add, ← List.replicate_succ]
    congr 1
    rw [Nat.succ_mul]
    omega

/-- Add a fixed natural number to a counter. -/
def numeral (i : κ) : ℕ → Command κ ι
  | 0 => .skip
  | n+1 => .seq (.inc i) (numeral i n)

theorem exec_numeral (i : κ) (n : ℕ) (v : Values κ) :
    Exec (numeral (ι := ι) i n) v (List.replicate n .idle) (setReg v i (v i+n)) := by
  induction n generalizing v with
  | zero =>
    have h : setReg v i (v i + 0) = v := by
      funext j
      by_cases hj : j = i <;> simp [setReg, hj]
    rw [h]
    exact .skip v
  | succ n ih =>
    have he : setReg (increase v i) i (increase v i i + n) = setReg v i (v i+(n+1)) := by
      funext j
      by_cases hj : j = i <;> simp [setReg, increase, hj, Nat.add_right_comm, Nat.add_assoc]
    have h := Exec.seq (Exec.inc i v) (ih (increase v i))
    rw [he] at h
    exact h

private def addTargets : List κ → Command κ ι
  | [] => .skip
  | j :: js => .seq (.inc j) (addTargets js)

private theorem exec_addTargets (js : List κ) (v : Values κ) :
    Exec (addTargets (ι := ι) js) v (List.replicate js.length .idle)
      (fun j => v j + js.count j) := by
  induction js generalizing v with
  | nil => simpa [addTargets] using (Exec.skip (ι := ι) v)
  | cons j js ih =>
    have h := Exec.seq (Exec.inc (ι := ι) j v) (ih (increase v j))
    have he : (fun k => increase v j k + js.count k) = fun k => v k + (j :: js).count k := by
      funext k
      by_cases hk : k = j
      · subst k
        simp [increase, Nat.add_right_comm, Nat.add_assoc]
      · simp [increase, hk, Ne.symm hk]
    rw [he] at h
    exact h

private def drain (src : κ) (targets : List κ) : Command κ ι :=
  .whileDec src (addTargets targets)

private def drained (v : Values κ) (src : κ) (targets : List κ) : Values κ :=
  fun j => if j = src then 0 else v j + v src * targets.count j

private theorem exec_drain (src : κ) (targets : List κ) (hsrc : src ∉ targets) (v : Values κ) :
    Exec (drain (ι := ι) src targets) v
      (List.replicate (v src * (targets.length+1)+1) .idle) (drained v src targets) := by
  let V (r : ℕ) (j : κ) := if j = src then r else v j + (v src - r) * targets.count j
  have hstart : V (v src) = v := by
    funext j
    by_cases hj : j = src <;> simp [V, hj]
  have hend : V 0 = drained v src targets := by
    funext j
    simp [V, drained]
  have hV (r : ℕ) (_ : r ≤ v src) : V r src = r := by simp [V]
  have hbody (r : ℕ) (hr : r < v src) :
      Exec (addTargets (ι := ι) targets) (decrease (V (r+1)) src)
        (List.replicate targets.length .idle) (V r) := by
    apply (show (fun j => decrease (V (r+1)) src j + targets.count j) = V r by
      funext j
      by_cases hj : j = src
      · subst j
        simp [decrease, V, List.count_eq_zero_of_not_mem hsrc]
      · have he : v src - r = (v src - (r+1)) + 1 := by omega
        simp [decrease, V, hj, he, Nat.add_mul, Nat.add_assoc]) ▸
          exec_addTargets (ι := ι) targets (decrease (V (r+1)) src)
  have he := exec_loop src (addTargets (ι := ι) targets) V
    (fun _ => List.replicate targets.length .idle) (v src) hV hbody
  rw [hstart, hend, loopTape_replicate] at he
  exact he

def clear (i : κ) : Command κ ι := .whileDec i .skip

theorem exec_clear (i : κ) (v : Values κ) :
    Exec (clear (ι := ι) i) v (List.replicate (v i+1) .idle) (setReg v i 0) := by
  have he : drained v i [] = setReg v i 0 := by
    funext j
    by_cases hj : j = i <;> simp [drained, setReg, hj]
  simpa [clear, drain, addTargets, he] using exec_drain (ι := ι) i [] (by simp) v

def move (src dst : κ) : Command κ ι := drain src [dst]

theorem exec_move {src dst : κ} (h : src ≠ dst) (v : Values κ) :
    Exec (move (ι := ι) src dst) v (List.replicate (2*v src+1) .idle)
      (setReg (setReg v src 0) dst (v dst+v src)) := by
  have he : drained v src [dst] = setReg (setReg v src 0) dst (v dst+v src) := by
    funext j
    by_cases hj : j = src
    · subst j
      simp [drained, h]
    · by_cases hk : j = dst
      · subst j
        simp [drained, hj]
      · simp [drained, hj, hk, Ne.symm hk]
  simpa [move, he, Nat.mul_comm] using exec_drain (ι := ι) src [dst] (by simp [h]) v

/-- Preserve the source while adding it to the destination. The scratch
counter starts at zero and is returned to zero. -/
def copy (src dst scratch : κ) : Command κ ι :=
  .seq (drain src [dst,scratch]) (move scratch src)

theorem exec_copy {src dst scratch : κ} (hsd : src ≠ dst) (hss : src ≠ scratch)
    (hds : dst ≠ scratch) (v : Values κ) (hz : v scratch = 0) :
    Exec (copy (ι := ι) src dst scratch) v (List.replicate (5*v src+2) .idle)
      (setReg v dst (v dst+v src)) := by
  let w := drained v src [dst,scratch]
  have ws : w src = 0 := by simp [w, drained]
  have wh : w scratch = v src := by
    simp [w, drained, Ne.symm hss, hds, hz]
  have hw : setReg (setReg w scratch 0) src (w src + w scratch) =
      setReg v dst (v dst+v src) := by
    funext j
    by_cases hs : j = src
    · subst j
      simp [ws, wh, hsd]
    · by_cases hd : j = dst
      · subst j
        simp [hs, hds, w, drained, Ne.symm hds]
      · by_cases hh : j = scratch
        · subst j
          simp [hs, hd, hz]
        · simp [hs, hd, hh, w, drained, Ne.symm hd, Ne.symm hh]
  have he := Exec.seq (exec_drain (ι := ι) src [dst,scratch] (by simp [hsd, hss]) v)
    (exec_move (ι := ι) hss.symm w)
  change Exec (copy src dst scratch) v
    (List.replicate (v src * (([dst,scratch] : List κ).length+1)+1) .idle ++
      List.replicate (2*w scratch+1) .idle)
    (setReg (setReg w scratch 0) src (w src + w scratch)) at he
  rw [hw, wh, ← List.replicate_add] at he
  have hlen : v src * (([dst,scratch] : List κ).length+1)+1+(2*v src+1) = 5*v src+2 := by
    simp
    omega
  rwa [hlen] at he

@[simp] theorem setReg_value (v : Values κ) (i : κ) : setReg v i (v i) = v := by
  funext j
  by_cases hj : j = i <;> simp [setReg, hj]

/-- Run a decreasing loop initialized from a counter that is available to
the body. The loop's own counter and the scratch counter start at zero. -/
def forLoop (count loop scratch : κ) (body : Command κ ι) : Command κ ι :=
  .seq (copy count loop scratch) (.whileDec loop body)

theorem exec_forLoop {count loop scratch : κ} (hcl : count ≠ loop)
    (hcs : count ≠ scratch) (hls : loop ≠ scratch) (body : Command κ ι)
    (v : Values κ) (hl : v loop = 0) (hs : v scratch = 0)
    (V : ℕ → Values κ) (ticks : ℕ → List (Op ι))
    (hstart : V (v count) = setReg v loop (v count))
    (hv : ∀ r ≤ v count, V r loop = r)
    (hbody : ∀ r < v count, Exec body (decrease (V (r+1)) loop) (ticks r) (V r)) :
    Exec (forLoop count loop scratch body) v
      (List.replicate (5*v count+2) .idle ++ loopTape ticks (v count)) (V 0) := by
  have hc := exec_copy (ι := ι) hcl hcs hls v hs
  rw [hl, zero_add, ← hstart] at hc
  exact hc.seq (exec_loop loop body V ticks (v count) hv hbody)

/-- Accumulate a product formed by preserving copies of the right operand. -/
def multiplyAdd (lhs rhs dst loop scratch : κ) : Command κ ι :=
  forLoop lhs loop scratch (copy rhs dst scratch)

theorem exec_multiplyAdd {lhs rhs dst loop scratch : κ}
    (hll : lhs ≠ loop) (hls : lhs ≠ scratch)
    (hrl : rhs ≠ loop) (hrs : rhs ≠ scratch) (hrd : rhs ≠ dst)
    (hdl : dst ≠ loop) (hds : dst ≠ scratch) (hls' : loop ≠ scratch)
    (v : Values κ) (hl : v loop = 0) (hs : v scratch = 0) :
    Exec (multiplyAdd (ι := ι) lhs rhs dst loop scratch) v
      (List.replicate (v lhs * (5*v rhs+8)+3) .idle)
      (setReg v dst (v dst + v lhs * v rhs)) := by
  let V (r : ℕ) := setReg (setReg v dst (v dst + (v lhs - r) * v rhs)) loop r
  have hstart : V (v lhs) = setReg v loop (v lhs) := by simp [V]
  have hend : V 0 = setReg v dst (v dst + v lhs * v rhs) := by
    have hz : setReg v dst (v dst + v lhs * v rhs) loop = 0 := by
      simp [Ne.symm hdl, hl]
    simp only [V, Nat.sub_zero]
    rw [← hz, setReg_value]
  have hV (r : ℕ) (_ : r ≤ v lhs) : V r loop = r := by simp [V]
  have hbody (r : ℕ) (hr : r < v lhs) :
      Exec (copy (ι := ι) rhs dst scratch) (decrease (V (r+1)) loop)
        (List.replicate (5*v rhs+2) .idle) (V r) := by
    let w := decrease (V (r+1)) loop
    have hz : w scratch = 0 := by simp [w, decrease, V, Ne.symm hls', Ne.symm hds, hs]
    have hy : w rhs = v rhs := by simp [w, decrease, V, hrl, hrd]
    have hd : w dst = v dst + (v lhs-(r+1))*v rhs := by simp [w, decrease, V, hdl]
    have hp : setReg w dst (w dst + v rhs) = V r := by
      funext j
      by_cases hj : j = dst
      · subst j
        have ha : v lhs - r = (v lhs - (r+1)) + 1 := by omega
        simp [V, hd, hdl, ha, add_mul, Nat.add_assoc]
      · by_cases hk : j = loop
        · subst j
          simp [w, decrease, V, hj]
        · simp [w, decrease, V, hj, hk]
    have he := exec_copy (ι := ι) hrd hrs hds w hz
    rw [hy, hp] at he
    exact he
  have h := exec_forLoop hll hls hls' (copy (ι := ι) rhs dst scratch) v hl hs V
    (fun _ => List.replicate (5*v rhs+2) .idle) hstart hV hbody
  rw [hend, loopTape_replicate, ← List.replicate_add] at h
  have hlen : 5*v lhs+2 + (v lhs * (5*v rhs+2+1)+1) = v lhs * (5*v rhs+8)+3 := by ring
  rwa [hlen] at h

def emitList : List (Op ι) → Command κ ι
  | [] => .skip
  | op :: ops => .seq (.emit op) (emitList ops)

theorem exec_emitList (ops : List (Op ι)) (v : Values κ) :
    Exec (emitList ops) v ops v := by
  induction ops with
  | nil => exact .skip v
  | cons op ops ih => exact (Exec.emit op v).seq ih


end Networks.MatrixCompile.Command

#print axioms Networks.MatrixCompile.Command.exec_loop
#print axioms Networks.MatrixCompile.Command.exec_copy
#print axioms Networks.MatrixCompile.Command.exec_multiplyAdd
