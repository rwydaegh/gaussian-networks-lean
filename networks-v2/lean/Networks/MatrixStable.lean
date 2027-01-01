import Networks.MatrixSound
import Networks.MatrixBoundTransport
import Networks.MatrixTransportWord
import Networks.MatrixRender
import Networks.MatrixRenderSize

/-! Quadratic signed support control from a concrete finite counter printer
and the inverse-polynomial gaps for the seed lists. -/
noncomputable section
namespace Networks.MatrixSample
open MatrixProgram MatrixPrinted MatrixTruncate MatrixBound MatrixAdmission
open scoped Matrix Matrix.Norms.Frobenius
variable {d k : ℕ} {Q κ : Type}

def renderFactor (s : Seeds d k) (n : ℕ) : ℝ :=
  (MatrixRender.rowBound n (s n).size : ℝ) + 1

theorem render_factor_poly {s : Seeds d k} (h : Poly (fun n => ((s n).size : ℝ))) :
    Poly (renderFactor s) := by
  have ha := ((h.add Poly.natCast).add (Poly.const 1 zero_le_one)).pow 2
  change Poly (fun n => renderFactor s n)
  simpa only [renderFactor, MatrixRender.rowBound, Nat.cast_add, Nat.cast_pow, Nat.cast_mul,
    Nat.cast_one, Nat.cast_ofNat] using
    ((Poly.const 200000 (by norm_num)).mul ha).add (Poly.const 1 zero_le_one)

theorem decodes_render (s : Seeds d k) : Decodes s (renderFactor s) := by
  intro n m A hA e he hrows
  exact MatrixRender.sound_of_letters (s n) A hA he (Nat.cast_nonneg _)
    hrows (fun row hr => by exact_mod_cast (MatrixRender.row_size_le (s n) row hr).2)

variable [Fintype Q] [Fintype κ]
variable (p : Fixed Q (Symbol d k) κ) (L : ℕ)

theorem transports_of_poly {u : ℕ → ℝ} (hu : Poly u) :
    ∃ t, Poly t ∧ Transports p L u t := by
  obtain ⟨t,ht,ht'⟩ := exists_bit_transport_envelope d k hu
  refine ⟨t,ht,?_⟩
  intro N _ x hx c M r n
  exact (MatrixTransport.ambient_word_transport (Symbol.pins d k)
    (Symbol.valid d k) hx (M n) (M (n+1)) (r n) (r (n+1))).trans
      (div_le_div_of_nonneg_right (ht' n _ (delta_nonneg p L x)) (Nat.cast_nonneg _))

/-- The order of choices is fixed. The seed lists, printer and period are
chosen once. The result is one bound for all directions and all dimensions. -/
theorem stable {g : Names d} {s : Seeds d k} {C : ℕ → ℝ}
    (hd : 0 < d) (hk : 2 * (256 : ℝ)^2 < base k)
    (hc : ∀ i j, (g i j).val ∈ Set.Icc (0:ℚ) 1)
    (hg : Gaps g s C) (hp : Prints p L s) {K : Set (Fin d → ℝ)}
    (hK : ∀ i, (fun j => ((g i j).val : ℝ)) ∈ K) :
    (ambient p L).Stable K := by
  let u := fun n => renderFactor s n * scale p L
  have hu : Poly u := (render_factor_poly hg.size).mul (Poly.const _ (scale_nonneg p L))
  obtain ⟨t,ht,htr⟩ := transports_of_poly p L hu
  have hunit (i : ℕ) (j : Fin d) : ((g i j).val : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    exact ⟨by exact_mod_cast (hc i j).1, by exact_mod_cast (hc i j).2⟩
  exact stable_of_poly (ambient p L) K (fun i j => ((g i j).val : ℝ))
    (fun n i => word k n (g i)) hK hunit (fun _ _ => word_prefix _)
    (fun n i => in_cube (g i) (hc i) k n) hk 262144 (by norm_num)
    (total d k u (coefficient s C) t) (total_poly hu (coefficient_poly hg) ht)
    (data p L hd hg hp (decodes_render s) ht htr)

end Networks.MatrixSample
#print axioms Networks.MatrixSample.stable
