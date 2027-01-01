import Capacity.ChannelCode

/-!
Finite certificates for a relay network. A table specifies the numbers of messages,
times and paths, then a list indexed by paths. Each path gives a message number
and, for each node and time, a transmitted value and the endpoints of a noise
interval. Missing rows and entries read as zero.
-/

noncomputable section
namespace Networks.Enum

open Capacity

abbrev CellData := QCode × QCode × QCode
abbrev PathData := ℕ × List (List CellData)
abbrev Table := ℕ × ℕ × ℕ × List PathData

namespace Table

def m (r : Table) := r.1
def n (r : Table) := r.2.1
def N (r : Table) := r.2.2.1

def node {ι : Type} [Fintype ι] (i : Option ι) : ℕ :=
  (Fintype.equivFin (Option ι) i).val

def row (r : Table) (a : ℕ) : PathData := r.2.2.2.getD a (0, [])

def msg (r : Table) (a : ℕ) : ℕ := (r.row a).1

def entry (r : Table) (a i t : ℕ) : CellData :=
  ((r.row a).2.getD i []).getD t ((0,0,0),(0,0,0),(0,0,0))

def sent (r : Table) (a i t : ℕ) : QCode := (r.entry a i t).1
def lo (r : Table) (a i t : ℕ) : QCode := (r.entry a i t).2.1
def hi (r : Table) (a i t : ℕ) : QCode := (r.entry a i t).2.2

theorem m_prim : Primrec m := Primrec.fst
theorem n_prim : Primrec n := Primrec.fst.comp Primrec.snd
theorem N_prim : Primrec N := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)

theorem row_prim : Primrec₂ row :=
  (Primrec.list_getD (0, [])).comp
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))) Primrec.snd

theorem msg_prim : Primrec₂ msg :=
  Primrec.fst.comp (row_prim.comp Primrec.fst Primrec.snd)

theorem entry_prim :
    Primrec (fun p : Table × ℕ × ℕ × ℕ => entry p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have hr : Primrec (fun p : Table × ℕ × ℕ × ℕ => row p.1 p.2.1) :=
    row_prim.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
  exact (Primrec.list_getD _).comp
    ((Primrec.list_getD []).comp (Primrec.snd.comp hr)
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))

theorem sent_prim :
    Primrec (fun p : Table × ℕ × ℕ × ℕ => sent p.1 p.2.1 p.2.2.1 p.2.2.2) :=
  Primrec.fst.comp entry_prim

theorem lo_prim :
    Primrec (fun p : Table × ℕ × ℕ × ℕ => lo p.1 p.2.1 p.2.2.1 p.2.2.2) :=
  Primrec.fst.comp (Primrec.snd.comp entry_prim)

theorem hi_prim :
    Primrec (fun p : Table × ℕ × ℕ × ℕ => hi p.1 p.2.1 p.2.2.1 p.2.2.2) :=
  Primrec.snd.comp (Primrec.snd.comp entry_prim)

theorem m_comp : Computable m := m_prim.to_comp
theorem n_comp : Computable n := n_prim.to_comp
theorem N_comp : Computable N := N_prim.to_comp

theorem msg_comp : Computable₂ msg := msg_prim.to_comp

theorem sent_comp :
    Computable (fun p : Table × ℕ × ℕ × ℕ => sent p.1 p.2.1 p.2.2.1 p.2.2.2) :=
  sent_prim.to_comp

theorem lo_comp :
    Computable (fun p : Table × ℕ × ℕ × ℕ => lo p.1 p.2.1 p.2.2.1 p.2.2.2) :=
  lo_prim.to_comp

theorem hi_comp :
    Computable (fun p : Table × ℕ × ℕ × ℕ => hi p.1 p.2.1 p.2.2.1 p.2.2.2) :=
  hi_prim.to_comp

end Table
end Networks.Enum
