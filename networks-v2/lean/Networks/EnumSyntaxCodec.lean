import Networks.EnumPaths
import Networks.EnumSyntaxBase

/-! Encoding and decoding finite path certificates and their rational gain matrices. -/

noncomputable section
namespace Networks.Enum.Table

open Capacity

variable {ι : Type} [Fintype ι] {n N : ℕ}

def nodeEquiv (ι : Type) [Fintype ι] := Fintype.equivFin (Option ι)

theorem node_injective : Function.Injective (node (ι := ι)) :=
  Fin.val_injective.comp (nodeEquiv ι).injective

def paths (ι : Type) [Fintype ι] (r : Table) (a : Fin r.N) : Path ι r.n where
  msg := r.msg a.val
  sent i t := (r.sent a.val (node i) t.val).val
  lo i t := (r.lo a.val (node i) t.val).val
  hi i t := (r.hi a.val (node i) t.val).val

def encode (m : ℕ) (p : Fin N → Path ι n) : Table :=
  (m, n, N, List.ofFn fun a : Fin N =>
    ((p a).msg, List.ofFn fun j : Fin (Fintype.card (Option ι)) =>
      let i := (nodeEquiv ι).symm j
      List.ofFn fun t : Fin n =>
        (QCode.ofRat ((p a).sent i t), QCode.ofRat ((p a).lo i t),
          QCode.ofRat ((p a).hi i t))))

private theorem getD_ofFn {α : Type} {k : ℕ} (f : Fin k → α) (j : Fin k) (d : α) :
    (List.ofFn f).getD j.val d = f j := by
  simp [List.getD_eq_getElem?_getD, j.isLt]

@[simp] theorem paths_encode (m : ℕ) (p : Fin N → Path ι n) :
    paths ι (encode m p) = p := by
  funext a
  change Fin N at a
  simp only [paths, Table.n, msg, sent, lo, hi, entry, row, encode, node, nodeEquiv, getD_ofFn,
    Equiv.symm_apply_apply, QCode.val_ofRat]

/-- Number of coordinates, index of the sink (source for inputs), and gain matrix.
The relay order is arbitrary. No level information is needed by the tests. -/
abbrev Net := ℕ × ℕ × List (List QCode)

def gain (H : FullRelayChannel ι) : Option ι → Option ι → ℚ
  | none, none => H.direct
  | none, some j => H.sink j
  | some i, none => H.source i
  | some i, some j => H.gain i j

def network (H : FullRelayChannel ι) : Net :=
  (Fintype.card (Option ι), node (none : Option ι),
    List.ofFn fun i : Fin (Fintype.card (Option ι)) =>
    List.ofFn fun j : Fin (Fintype.card (Option ι)) =>
      QCode.ofRat (gain H ((nodeEquiv ι).symm i) ((nodeEquiv ι).symm j)))

@[simp] theorem network_card (H : FullRelayChannel ι) :
    (network H).1 = Fintype.card (Option ι) := rfl

def coeff (d : Net) (i j : ℕ) : QCode :=
  (d.2.2.getD i []).getD j (0,0,0)

@[simp] theorem network_coeff (H : FullRelayChannel ι) (i j : Option ι) :
    (coeff (network H) (node i) (node j)).val = gain H i j := by
  simp only [coeff, network, node, nodeEquiv, getD_ofFn, Equiv.symm_apply_apply,
    QCode.val_ofRat]

theorem coeff_prim : Primrec (fun p : Net × ℕ × ℕ => coeff p.1 p.2.1 p.2.2) :=
  (Primrec.list_getD _).comp
    ((Primrec.list_getD []).comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)

end Networks.Enum.Table
