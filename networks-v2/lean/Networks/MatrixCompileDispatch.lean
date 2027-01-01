import Networks.MatrixCompileArithmetic

/-! A finite branch on a small counter value. The selector is consumed
before running the chosen command. -/

namespace Networks.MatrixCompile.Command

open Networks.MatrixProgram (Op)

variable {κ ι : Type} [DecidableEq κ]

def dispatch (selector : κ) : List (Command κ ι) → Command κ ι
  | [] => .skip
  | c :: cs => .testDec selector c (dispatch selector cs)

theorem exec_dispatch (selector : κ) (cs : List (Command κ ι)) (v : Values κ)
    {xs : List (Op ι)} {w : Values κ} (ht : v selector < cs.length)
    (h : Exec cs[v selector] (setReg v selector 0) xs w) :
    Exec (dispatch selector cs) v (List.replicate (v selector+1) .idle ++ xs) w := by
  induction cs generalizing v with
  | nil => simp at ht
  | cons c cs ih =>
    match hz : v selector with
    | 0 =>
      have he : setReg v selector 0 = v := by rw [← hz, setReg_value]
      have hp : Exec c v xs w := by simpa [hz, he] using h
      simpa [dispatch, hz] using (Exec.testZero (b := dispatch selector cs) hz hp)
    | n+1 =>
      let u := decrease v selector
      have hu : u selector = n := by simp [u, decrease, hz]
      have hset : setReg u selector 0 = setReg v selector 0 := by
        funext j
        by_cases hj : j = selector <;> simp [u, setReg, decrease, hj]
      have ht' : u selector < cs.length := by simpa [hz, hu] using ht
      have hc : Exec cs[u selector] (setReg u selector 0) xs w := by
        simpa [hz, hu, hset] using h
      have hp := Exec.testPos (a := c) (by omega : 0 < v selector) (ih u ht' hc)
      simpa [dispatch, hz, u, hu, List.replicate_succ] using hp

end Networks.MatrixCompile.Command

#print axioms Networks.MatrixCompile.Command.exec_dispatch
