import Networks.EnumNoiseBlocks
import Networks.RelayModel

/-! Transform a long sample of a relay code to the independent noise arrays
used by its inner blocks. The silent coordinates are discarded. -/

noncomputable section
namespace Networks.Enum

open Letters.Channel MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {ι : Type} {B n : ℕ}

abbrev Noise (ι : Type) (n : ℕ) := (ι → Space n) × Space n

def noiseLaw (ι : Type) [Fintype ι] (n : ℕ) : Measure (Noise ι n) :=
  (Measure.pi (fun _ : ι => stdGaussian (Space n))).prod (stdGaussian (Space n))

instance noiseLaw_probability (ι : Type) [Fintype ι] (n : ℕ) :
    IsProbabilityMeasure (noiseLaw ι n) := by
  unfold noiseLaw
  infer_instance

def splitNoise (w : Noise ι (B * (n + 1))) (b : Fin B) : Noise ι n :=
  (fun i => part b (w.1 i), part b w.2)

theorem measurePreserving_reassoc [Fintype ι] (c : RelayCode ι n) :
    MeasurePreserving (fun w : c.Sample => (w.1.1, w.1.2, w.2)) c.law
      ((Letters.Fano.uniform c.M).prod (noiseLaw ι n)) :=
  measurePreserving_prodAssoc (Letters.Fano.uniform c.M)
    (Measure.pi (fun _ : ι => stdGaussian (Space n))) (stdGaussian (Space n))

theorem measurePreserving_unassoc [Fintype ι] (c : RelayCode ι n) :
    MeasurePreserving (fun w : c.M × Noise ι n => ((w.1, w.2.1), w.2.2))
      ((Letters.Fano.uniform c.M).prod (noiseLaw ι n)) c.law :=
  (measurePreserving_prodAssoc (Letters.Fano.uniform c.M)
    (Measure.pi (fun _ : ι => stdGaussian (Space n))) (stdGaussian (Space n))).symm
      MeasurableEquiv.prodAssoc

private theorem dropLast_inner (y : Space (n + 1)) (x : Space n) :
    ⟪dropLast y, x⟫ = ⟪y, pad x⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_castSucc (n := n)]
  simp

theorem measurePreserving_dropLast (n : ℕ) :
    MeasurePreserving (dropLast (n := n)) (stdGaussian (Space (n + 1)))
      (stdGaussian (Space n)) := by
  have hm := (dropLast (n := n)).continuous_of_finiteDimensional.measurable
  refine ⟨hm, Measure.ext_of_charFun ?_⟩
  funext x
  have he : charFun ((stdGaussian (Space (n + 1))).map dropLast) x =
      charFun (stdGaussian (Space (n + 1))) (pad x) := by
    rw [charFun_apply, charFun_apply, integral_map hm.aemeasurable (by fun_prop)]
    simp_rw [dropLast_inner]
  rw [he, charFun_stdGaussian, charFun_stdGaussian, ← Complex.ofReal_pow, pad_energy, Complex.ofReal_pow]

theorem measurePreserving_parts (B n : ℕ) :
    MeasurePreserving (fun x : Space (B * (n + 1)) => fun b => part b x)
      (stdGaussian (Space (B * (n + 1))))
      (Measure.pi (fun _ : Fin B => stdGaussian (Space n))) :=
  (measurePreserving_pi (fun _ : Fin B => stdGaussian (Space (n + 1)))
    (fun _ => stdGaussian (Space n)) (f := fun _ => dropLast)
    (fun _ => measurePreserving_dropLast n)).comp measurePreserving_splitBlock

/-- Product over rows and columns equals the product over pairs. -/
theorem measurePreserving_uncurry (I J : Type) [Fintype I] [Fintype J]
    {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] :
    MeasurePreserving (MeasurableEquiv.curry I J X).symm
      (Measure.pi fun _ : I => Measure.pi fun _ : J => μ)
      (Measure.pi fun _ : I × J => μ) := by
  let e := (MeasurableEquiv.curry I J X).symm
  refine ⟨e.measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
  have he : e ⁻¹' Set.univ.pi s =
      Set.univ.pi fun i => Set.univ.pi fun j => s (i, j) := by
    ext x
    simp [e, Set.mem_pi, Prod.forall, MeasurableEquiv.coe_curry_symm]
  rw [Measure.map_apply e.measurable (MeasurableSet.univ_pi hs), he, Measure.pi_pi,
    Fintype.prod_prod_type]
  simp only [Measure.pi_pi]

/-- Interchange two finite independent indices. -/
theorem measurePreserving_transpose (I J : Type) [Fintype I] [Fintype J]
    {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun (w : I → J → X) j i => w i j)
      (Measure.pi fun _ : I => Measure.pi fun _ : J => μ)
      (Measure.pi fun _ : J => Measure.pi fun _ : I => μ) := by
  have h : MeasurePreserving (fun (w : I → J → X) (p : J × I) => w p.2 p.1)
      (Measure.pi fun _ : I => Measure.pi fun _ : J => μ)
      (Measure.pi fun _ : J × I => μ) := by
    have hm : Measurable (fun (w : I → J → X) (p : J × I) => w p.2 p.1) :=
      measurable_pi_iff.mpr fun p =>
        (measurable_pi_apply p.1).comp (measurable_pi_apply p.2)
    refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
    have he : (fun (w : I → J → X) (p : J × I) => w p.2 p.1) ⁻¹' Set.univ.pi s =
        Set.univ.pi fun i => Set.univ.pi fun j => s (j, i) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Prod.forall]
      exact forall_comm
    rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), he, Measure.pi_pi,
      Fintype.prod_prod_type]
    simp only [Measure.pi_pi]
    exact Finset.prod_comm
  exact ((measurePreserving_uncurry J I μ).symm (MeasurableEquiv.curry J I X).symm).comp h

/-- All the relay noises and the independent sink noise in each active
block jointly have the inner noise law, independently across blocks. -/
theorem measurePreserving_splitNoise (ι : Type) [Fintype ι] (B n : ℕ) :
    MeasurePreserving (splitNoise (ι := ι) (B := B) (n := n))
      (noiseLaw ι (B * (n + 1))) (Measure.pi fun _ : Fin B => noiseLaw ι n) := by
  have hparts := measurePreserving_parts B n
  have hrelay := (measurePreserving_transpose ι (Fin B) (stdGaussian (Space n))).comp
    (measurePreserving_pi (fun _ : ι => stdGaussian (Space (B * (n + 1))))
      (fun _ => Measure.pi (fun _ : Fin B => stdGaussian (Space n)))
      (f := fun _ x b => part b x) (fun _ => hparts))
  have hzip := (measurePreserving_arrowProdEquivProdArrow (ι → Space n) (Space n) (Fin B)
    (fun _ => Measure.pi (fun _ : ι => stdGaussian (Space n)))
    (fun _ => stdGaussian (Space n))).symm (MeasurableEquiv.arrowProdEquivProdArrow _ _ _)
  exact hzip.comp (hrelay.prod hparts)

end Networks.Enum
