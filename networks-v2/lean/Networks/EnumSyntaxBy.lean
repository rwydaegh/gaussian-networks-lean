import Networks.EnumSyntaxCodec

/-!
Arbitrary labels for the nodes. An input may list relays in any order, with
one distinguished index for the source column and the sink row.
-/

noncomputable section
namespace Networks.Enum.Table

open Capacity

variable {ι : Type} {n N : ℕ}

def pathsBy (d : Net) (e : Option ι ≃ Fin d.1) (r : Table) (a : Fin r.N) :
    Path ι r.n where
  msg := r.msg a.val
  sent i t := (r.sent a.val (e i).val t.val).val
  lo i t := (r.lo a.val (e i).val t.val).val
  hi i t := (r.hi a.val (e i).val t.val).val

def encodeBy (d : Net) (e : Option ι ≃ Fin d.1) (m : ℕ) (p : Fin N → Path ι n) : Table :=
  (m, n, N, List.ofFn fun a : Fin N =>
    ((p a).msg, List.ofFn fun j : Fin d.1 =>
      List.ofFn fun t : Fin n =>
        (QCode.ofRat ((p a).sent (e.symm j) t), QCode.ofRat ((p a).lo (e.symm j) t),
          QCode.ofRat ((p a).hi (e.symm j) t))))

private theorem getD_ofFn_by {α : Type} {k : ℕ} (f : Fin k → α) (j : Fin k) (v : α) :
    (List.ofFn f).getD j.val v = f j := by
  simp [List.getD_eq_getElem?_getD, j.isLt]

@[simp] theorem pathsBy_encodeBy (d : Net) (e : Option ι ≃ Fin d.1)
    (m : ℕ) (p : Fin N → Path ι n) : pathsBy d e (encodeBy d e m p) = p := by
  funext a
  change Fin N at a
  simp only [pathsBy, Table.n, msg, sent, lo, hi, entry, row, encodeBy, getD_ofFn_by,
    Equiv.symm_apply_apply, QCode.val_ofRat]

theorem pathsBy_network [Fintype ι] (H : FullRelayChannel ι) (r : Table) :
    pathsBy (network H) (nodeEquiv ι) r = paths ι r := rfl

end Networks.Enum.Table
