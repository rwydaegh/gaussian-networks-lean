import Networks.GapHeadline

/-! A finite rational gain-table representation of the direct reduction. -/

noncomputable section

namespace Networks.GapCore

open Capacity

/-- Each row contains the source gain, sink gain and incoming relay gains. -/
abbrev Row := QCode × QCode × List QCode
abbrev DirectData := ℕ × List Row

private def boolFin : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := i = 1
  left_inv b := by cases b <;> decide
  right_inv i := by fin_cases i <;> decide

/-- Relay indices run over six stages, two graph coordinates and user type. -/
def relayIndex (m slots : ℕ) : Gap.Node (Users (Fin m) (Fin slots)) ≃ Fin (6 * (m * slots * 2)) :=
  Gap.nodeEquiv.trans ((Equiv.prodCongr (Equiv.refl _) <|
    (Equiv.prodCongr finProdFinEquiv boolFin).trans finProdFinEquiv).trans finProdFinEquiv)

private def rowAt (d : DirectData) (i : ℕ) : Row := d.2.getD i ((0,0,0),(0,0,0),[])

/-- Decode a gain table on the fixed stage order. -/
def decode (slots : ℕ) (d : DirectData) : RelayChannel (Gap.Node (Users (Fin d.1) (Fin slots))) where
  source v := (rowAt d (relayIndex d.1 slots v)).1.val
  sink v := (rowAt d (relayIndex d.1 slots v)).2.1.val
  gain v u := if Gap.level u < Gap.level v then
      ((rowAt d (relayIndex d.1 slots v)).2.2.getD (relayIndex d.1 slots u) (0,0,0)).val
    else 0
  level := Gap.level
  acyclic := by
    intro i j h
    by_contra hn
    exact h (ite_eq_right hn)

private theorem tabulate_comp {A B : Type} [Primcodable A] [Primcodable B]
    {n : A → ℕ} {f : A → ℕ → B} (hn : Computable n) (hf : Computable₂ f) :
    Computable (fun a => List.ofFn fun i : Fin (n a) => f a i.val) := by
  have step : Computable₂ (fun a : A => fun b : ℕ × List B => b.2 ++ [f a b.1]) :=
    Computable₂.mk (Computable.list_concat.comp (Computable.snd.comp Computable.snd)
      (hf.comp Computable.fst (Computable.fst.comp Computable.snd)))
  refine (Computable.nat_rec hn (Computable.const []) step).of_eq fun a => ?_
  induction n a with
  | zero => rfl
  | succ k ih =>
    rw [List.ofFn_succ', List.concat_eq_append]
    exact congrArg (fun l : List B => l ++ [f a k]) ih

/-- Computable random access to the rational gain codes of the direct graph. -/
structure DirectAccess {slots : ℕ} (count : ℕ → ℕ)
    (E : (e : ℕ) → EdgeSet (Fin (count e)) (Fin slots)) (l : Links) (h : Bool → ℚ) where
  source : ℕ × ℕ → QCode
  sink : ℕ × ℕ → QCode
  gain : ℕ × ℕ × ℕ → QCode
  source_comp : Computable source
  sink_comp : Computable sink
  gain_comp : Computable gain
  source_eq : ∀ e v, (source (e, relayIndex (count e) slots v)).val =
    (Gap.channel (channel (E e) l) (fun i => h i.2)).source v
  sink_eq : ∀ e v, (sink (e, relayIndex (count e) slots v)).val =
    (Gap.channel (channel (E e) l) (fun i => h i.2)).sink v
  gain_eq : ∀ e v u, (gain (e, relayIndex (count e) slots v, relayIndex (count e) slots u)).val =
    (Gap.channel (channel (E e) l) (fun i => h i.2)).gain v u

variable {slots : ℕ} {count : ℕ → ℕ} {E : (e : ℕ) → EdgeSet (Fin (count e)) (Fin slots)}
  {l : Links} {h : Bool → ℚ} (A : DirectAccess count E l h)

def directRelayCount (slots m : ℕ) := 6 * (m * slots * 2)

abbrev encode (e : ℕ) : DirectData :=
  (count e, List.ofFn fun i : Fin (directRelayCount slots (count e)) =>
    (A.source (e,i), A.sink (e,i), List.ofFn fun j : Fin (directRelayCount slots (count e)) => A.gain (e,i,j)))

theorem encode_computable (hc : Computable count) : Computable (encode A) := by
  have hsize : Computable (fun e => directRelayCount slots (count e)) :=
    Primrec.nat_mul.to_comp.comp (Computable.const 6)
      (Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.to_comp.comp hc (Computable.const slots))
        (Computable.const 2))
  have rows : Computable (fun p : ℕ × ℕ => List.ofFn fun j : Fin (directRelayCount slots (count p.1)) =>
      A.gain (p.1,p.2,j)) := tabulate_comp (f := fun (p : ℕ × ℕ) j => A.gain (p.1,p.2,j)) (hsize.comp Computable.fst)
    (Computable₂.mk (A.gain_comp.comp ((Computable.fst.comp Computable.fst).pair
      ((Computable.snd.comp Computable.fst).pair Computable.snd))))
  exact hc.pair (tabulate_comp (f := fun e i => (A.source (e,i), A.sink (e,i),
    List.ofFn fun j : Fin (directRelayCount slots (count e)) => A.gain (e,i,j))) hsize (Computable₂.mk
    (A.source_comp.pair (A.sink_comp.pair rows))))

private theorem row_encode (e : ℕ) (i : Fin (directRelayCount slots (count e))) :
    rowAt (encode A e) i =
      (A.source (e,i), A.sink (e,i), List.ofFn fun j : Fin (directRelayCount slots (count e)) => A.gain (e,i,j)) := by
  simp [rowAt,List.getD_eq_getElem?_getD,i.isLt]

private theorem gain_encode (e : ℕ) (i j : Fin (directRelayCount slots (count e))) :
    (rowAt (encode A e) i).2.2.getD j (0,0,0) = A.gain (e,i,j) := by
  rw [row_encode]
  simp [List.getD_eq_getElem?_getD,j.isLt]

/-- The effective representation preserves the full rational channel, not
just its capacity. -/
theorem decode_encode (e : ℕ) : decode slots (encode A e) =
    Gap.channel (channel (E e) l) (fun i => h i.2) := by
  unfold decode Gap.channel
  congr 1
  · funext v
    rw [row_encode A e (relayIndex (count e) slots v)]
    exact A.source_eq e v
  · funext v u
    split_ifs with hlevel
    · rw [gain_encode A e (relayIndex (count e) slots v) (relayIndex (count e) slots u)]
      exact A.gain_eq e v u
    · by_contra he
      exact hlevel (Gap.acyclic _ _ _ _ (Ne.symm he))
  · funext v
    rw [row_encode A e (relayIndex (count e) slots v)]
    exact A.sink_eq e v

/-- A computable finite table and its decoder supply the encoding required
by the direct linear obstruction. -/
def directEncoding_of_access (hc : Computable count) :
    DirectEncoding count E l h DirectData (fun d => directRelayCount slots d.1 + 2)
      (fun d => (decode slots d).averageCapacity) (fun _ => True) where
  build := encode A
  effective := encode_computable A hc
  legal := fun _ => trivial
  nodes := fun _ => rfl
  semantics := fun e => congrArg RelayChannel.averageCapacity (decode_encode A e)

/-- The direct linear obstruction on actual serialized rational gain tables. -/
theorem no_direct_linear_tables (hslots : 1 < slots) (hc : Computable count) (hcPos : ∀ e, 0 < count e)
    (U : UniformCore count E) (haccess : ∀ h : Bool → ℚ, (∀ b, Exact.PosDyadic (h b) ∧ h b < 1) →
      Nonempty (DirectAccess count E U.links h)) :
    ∃ a : ℚ, 0 < a ∧ ¬ ∃ estimate : DirectData →. QCode, Partrec estimate ∧
      ∀ d, ∃ q ∈ estimate d, |(q.val : ℝ) - (decode slots d).averageCapacity / Real.log 2| ≤
        (a : ℝ) * (directRelayCount slots d.1 + 2 : ℕ) := by
  simpa using no_direct_linear hslots hc hcPos U (fun h hh =>
    ⟨directEncoding_of_access (Classical.choice (haccess h hh)) hc⟩)

end Networks.GapCore

#print axioms Networks.GapCore.no_direct_linear_tables
