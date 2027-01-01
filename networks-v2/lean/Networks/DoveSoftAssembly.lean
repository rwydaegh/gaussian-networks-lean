import Networks.DoveSoftBankAux
import Networks.DoveSoftWire
import Networks.DoveSoftCatalog

/-! The amplified signed rows supply all the wiring in the soft
catalogue, using the error budgets only for the two gate comparisons. -/

namespace Networks.Dove
noncomputable section

open Contexts

variable {V I : Type} [Fintype V] {n : I → ℕ}

private theorem soft_signProjection_commute {d : ℕ} {x y : Mat d} (h : Commute x y) :
    Commute (signProjection x) y := by
  show signProjection x * y = y * signProjection x
  simp only [signProjection, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    add_mul, mul_add, one_mul, mul_one, h.eq]

private theorem soft_commute_signProjection {d : ℕ} {x y : Mat d} (h : Commute x y) :
    Commute (signProjection x) (signProjection y) :=
  (soft_signProjection_commute (soft_signProjection_commute h).symm).symm

namespace SoftFamily

variable (F : SoftFamily V I n) (N : ℕ) (r : V)

theorem signed_wire {k : ℕ} (hN : 4 ≤ N) (hk : Fintype.card (Bits k) + 1 ≤ N)
    (j : Fin k) (term : Bits k → V) (aux : Aux k → V)
    (W : ∀ i, SoftBankRow (fun u => F.X i (term u)) j (F.tol i))
    (ha : ∀ i a, F.X i (aux a) = (W i).value a) :
    ∃ row : SignedWiring (D := F.catalog N r) k,
      row.distinguished = j ∧ row.term = term := by
  let ent (l : Fin k) (a b : Fin 3) := aux (.inl (l,a,b))
  let x (l : Fin k) := ent l 0 1
  let z (l : Fin k) := ent l 1 0
  let e (u : Bits k) := aux (.inr (.inl (false,u)))
  let t (u : Bits k) := aux (.inr (.inl (true,u)))
  let p := aux (.inr (.inr (false,false)))
  let q := aux (.inr (.inr (false,true)))
  let d := aux (.inr (.inr (true,false)))
  let g := aux (.inr (.inr (true,true)))
  have ht (i u) : F.X i (term u) = (W i).row.B u := ((W i).terms u).symm
  have he (i u) : F.X i (e u) = (W i).row.Z.outcome u := ha i _
  have hx (i l) : F.X i (x l) = signProjection ((W i).row.X.sign l) := by
    rw [(W i).x]
    exact ha i _
  have hz (i l) : F.X i (z l) = signProjection ((W i).row.Z.sign l) := by
    rw [(W i).z]
    exact ha i _
  have hg (i) : F.X i g = (W i).gate := ha i _
  have hp (i) : F.X i p = (W i).row.P := ha i _
  have hq (i) : F.X i q = (W i).row.P' j := ha i _
  have hd (i) : F.X i d = (W i).row.diagonal := ha i _
  have hcard : Fintype.card (Bits k) ≤ N := by omega
  obtain ⟨cx, ex, hxb, hxi⟩ := F.indicators N r hcard x (fun i => (W i).row.X) hx
  obtain ⟨cz, ez, hzb, hzi⟩ := F.indicators N r hcard z (fun i => (W i).row.Z) hz
  have hsquare (l : Fin k) :
      Nonempty (MagicWiring (D := F.catalog N r) (x l) (z l)) := by
    apply F.magic_wire N r hN (ent l) (fun i => (W i).magic l)
    intro i a b
    change _ = 2 * F.X i (aux (.inl (l,a,b))) - 1
    rw [ha, SoftBankRow.value, signProjection_sign]
  have hcross (l m : Fin k) (hne : l ≠ m) :
      Nonempty (BooleanWiring (D := F.catalog N r) (pairCoords (x l) (z m))) := by
    apply F.pair_wire N r hN
    intro i
    rw [hx, hz]
    apply soft_commute_signProjection
    simpa [Commute, SemiconjBy, signed, hne] using (W i).row.cross l m
  have hxt (l u) := F.pair_wire N r hN (x l) (term u) (by
    intro i
    rw [hx, ht]
    exact soft_signProjection_commute ((W i).row.X_B l u))
  have hzt (l u) := F.pair_wire N r hN (z l) (term u) (by
    intro i
    rw [hz, ht]
    exact soft_signProjection_commute ((W i).row.Z_B l u))
  have hmult (u) : ∀ i, F.X i (t u) = F.X i (e u) * F.X i (term u) := by
    intro i
    rw [he, ht]
    exact ha i _
  choose mult hbits using fun u => F.and_wire N r hN (e u) (term u) (t u) (by
    intro i
    rw [he, ht]
    exact (W i).commute_term u u) (hmult u)
  obtain ⟨un, hun⟩ := F.union_wire N r hk d t (by
    intro i
    simp only [hd, hmult, he, ht, SignedRow.diagonal]) (by
    intro i u v huv
    dsimp only [t]
    rw [ha, ha]
    exact (W i).products_orthogonal u v huv)
  obtain ⟨orth, horth⟩ := F.separate_wire N r hN g p false (by
    intro i
    rw [hg, hp]
    exact (W i).orth)
  obtain ⟨incl, hincl⟩ := F.separate_wire N r hN g q true (by
    intro i
    rw [hg, hq, ite_eq_left rfl]
    exact (W i).incl)
  obtain ⟨comm⟩ := F.pair_wire N r hN g d (by
    intro i
    rw [hg, hd]
    exact (W i).comm)
  exact ⟨{
    distinguished := j
    x := x
    z := z
    xquestion := cx
    zquestion := cz
    xlabels := ex
    zlabels := ez
    xbits := hxb
    zbits := hzb
    square := fun l => Classical.choice (hsquare l)
    cross := fun l m h => Classical.choice (hcross l m h)
    term := term
    xterm := fun l u => Classical.choice (hxt l u)
    zterm := fun l u => Classical.choice (hzt l u)
    e := e
    product := t
    ebits := fun s => hzi (e s) s (fun i => he i s)
    multiply := mult
    multiplyBits := hbits
    diagonal := d
    union := un
    unionBits := hun
    p := p
    p' := q
    gate := g
    pbits := hxi p zeroBits hp
    p'bits := hxi q (flip j zeroBits) hq
    gateOrth := orth
    gateOrthBits := horth
    gateContains := incl
    gateContainsBits := hincl
    gateCommutes := comm
  }, rfl, rfl⟩

#print axioms signed_wire

end SoftFamily
end
end Networks.Dove
