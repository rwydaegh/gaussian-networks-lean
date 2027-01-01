import Networks.ICSumCertificate

/-! Uniform inputs for an arbitrary number of senders and rational gains. -/

noncomputable section

namespace Networks.ICSum

open Capacity

/-- The user count and a row-major rational matrix. Missing entries read as zero. -/
abbrev Input := ℕ × List (List QCode)

def channel (p : Input) : ScalarIC (Fin p.1) :=
  ScalarIC.unit fun i j => ((p.2.getI i.val).getI j.val).val

structure Family (α : Type) [Primcodable α] where
  book : ∀ p : Input, Certificate (channel p) α
  valid_comp : Computable (fun x : Input × α => (book x.1).valid x.2)
  m_comp : Computable (fun x : Input × α => (book x.1).m x.2)
  n_comp : Computable (fun x : Input × α => (book x.1).n x.2)
  t_comp : Computable (fun x : Input × α => (book x.1).t x.2)

def EffectiveFamily : Prop := ∃ (α : Type) (_ : Primcodable α), Nonempty (Family α)

end Networks.ICSum
