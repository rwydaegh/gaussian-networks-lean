import Networks.ICSumVariableBounds
import Networks.ICSumVariableCertificate

/-! Uniform finite certificates for all interference channels. -/

namespace Networks.ICSum

open Variable in
/-- One finite-test enumeration works for every user count and every matrix
of rational gains. Both independent numerical stages belong to the certificate. -/
theorem effectiveFamily : EffectiveFamily :=
  effectiveFamily_of_tables (α := Book) Prod.fst users bound energy Computable.fst
    card_comp bound_comp energy_comp energy_iff (fun p c => (bound_spec p c).1)
    (fun p c => (bound_spec p c).2) represent

end Networks.ICSum
