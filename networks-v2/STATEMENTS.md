# Selected theorem statements

These are the types printed by Lean in the [declaration inventory](receipts/v2/snapshot/inventory.txt). Each entry links to the source. The listed axioms include transitive dependencies. The first two groups state the conclusions. Further groups include intermediate results whose hypotheses are discharged in the final proofs. See [the scope of the proofs](PAPER.md) for the meaning of the hypotheses.

Export SHA256 `b181bdbc91a293a8f89887e95d66c680c2316f47b92a0834f605b311bcd88ec2`

## Theorem 1 and the scalar corollary

### [Networks.Manuscript.main](lean/Networks/Final.lean#L8)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
Networks.Manuscript.RangeTheorem ∧ Networks.Manuscript.ScalarRange ∧ Networks.Manuscript.ApproximationTheorem
```

### [Networks.Manuscript.capacity_range](lean/Networks/TheoremOne.lean#L11)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
Networks.Manuscript.RangeTheorem
```

### [Networks.Manuscript.fixed_graph](lean/Networks/TheoremOne.lean#L14)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
∃ k,
  0 < k ∧
    ∃ w,
      ∀ (u : ℝ),
        Networks.Manuscript.UnitScale u →
          ∀ (x : ℝ),
            0 ≤ x →
              Networks.LeftCE x →
                ∃ H,
                  H.direct = 0 ∧
                    (w.atRate x).Fits H.toRelayChannel ∧
                      H.capacity / u = x ∧ H.averageCapacity / u = x ∧ H.maximalCapacity / u = x
```

### [Networks.Manuscript.relay_values](lean/Networks/TheoremOne.lean#L23)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
∀ (u : ℝ),
  Networks.Manuscript.UnitScale u → ∀ (x : ℝ), (∃ ι x_1 H, H.averageCapacity / u = x) ↔ 0 ≤ x ∧ Networks.LeftCE x
```

### [Networks.Manuscript.relay_degrees](lean/Networks/TheoremOne.lean#L28)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
∀ (u : ℝ),
  Networks.Manuscript.UnitScale u →
    ∀ (g : ℕ →. ℕ),
      (∃ ι x H, Networks.HasRealDegree (H.averageCapacity / u) g) ↔
        ∃ P, REPred P ∧ TuringEquivalent (Networks.setOracle P) g
```

### [Networks.Manuscript.halting_capacity](lean/Networks/TheoremOne.lean#L34)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
∃ k,
  0 < k ∧
    ∃ w H,
      H.direct = 0 ∧
        w.Fits H.toRelayChannel ∧
          H.capacity / Real.log 2 = Networks.digitSum Networks.quarterWeights Networks.Halts ∧
            H.averageCapacity / Real.log 2 = Networks.digitSum Networks.quarterWeights Networks.Halts ∧
              ¬Networks.IsComputableReal (H.averageCapacity / Real.log 2) ∧
                Networks.HasRealDegree (H.capacity / Real.log 2) (Networks.setOracle Networks.Halts) ∧
                  Networks.HasRealDegree (H.averageCapacity / Real.log 2) (Networks.setOracle Networks.Halts)
```

### [Networks.Manuscript.scalar_range](lean/Networks/TheoremOne.lean#L44)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
Networks.Manuscript.ScalarRange
```

### [Networks.Manuscript.scalar_values](lean/Networks/TheoremOne.lean#L47)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
∃ n,
  0 < n ∧
    ∀ (u : ℝ),
      Networks.Manuscript.UnitScale u →
        ∀ (A : ℝ),
          0 ≤ A ∧ Networks.LeftCE A ↔
            ∃ H, (∀ (i : Fin n), H.power i = 1) ∧ H.sumCapacity / u = A ∧ H.averageSumCapacity / u = A
```

### [Networks.Manuscript.scalar_degrees](lean/Networks/TheoremOne.lean#L53)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
∃ n,
  0 < n ∧
    ∀ (u : ℝ),
      Networks.Manuscript.UnitScale u →
        ∀ (g : ℕ →. ℕ),
          (∃ P, REPred P ∧ TuringEquivalent (Networks.setOracle P) g) ↔
            ∃ H,
              (∀ (i : Fin n), H.power i = 1) ∧
                H.sumCapacity = H.averageSumCapacity ∧ Networks.HasRealDegree (H.sumCapacity / u) g
```

## Theorem 2

### [Networks.Manuscript.approximation](lean/Networks/TheoremTwo.lean#L8)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
Networks.Manuscript.ApproximationTheorem
```

### [Networks.Manuscript.optimal_error](lean/Networks/TheoremTwo.lean#L11)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
(∃ estimate,
    Computable estimate ∧
      ∀ (d : Networks.GapAugEncode.Network) (G : ℕ),
        (Networks.GapAugEncode.decodeFull d).gainBound G →
          Networks.Manuscript.ErrorAt estimate d ↑(Networks.GapScale.scale (Networks.GapAugEncode.nodeCount d) G)) ∧
  ∃ b,
    0 < b ∧
      ∀ (power : Networks.GapSelected.PowerConstraint) (G : ℕ → ℕ),
        Computable G →
          (∀ (n : ℕ), 1 ≤ G n) →
            ∀ (lower : ℕ),
              ¬∃ estimate,
                  Partrec estimate ∧
                    ∀ (d : Networks.GapAugEncode.Network),
                      Networks.GapSelected.Eligible G lower d →
                        ∃ q ∈ estimate d,
                          |↑q.val - Networks.GapSelected.capacityNatsFor power d / Real.log 2| ≤
                            ↑b *
                              ↑(Networks.GapScale.scale (Networks.GapAugEncode.nodeCount d)
                                  (G (Networks.GapAugEncode.nodeCount d)))
```

### [Networks.Manuscript.cut_set_obstructions](lean/Networks/TheoremTwo.lean#L25)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
∃ b,
  0 < b ∧
    Networks.GapSelected.FormulaLower b ∧
      Networks.GapSelected.PaletteObstruction b ∧
        (∀ (lower : ℕ),
            ¬Networks.GapOracle.HasApproximation (fun d => lower ≤ Networks.GapAugEncode.nodeCount d)
                Networks.GapSelected.capacityNats Networks.GapSelected.cutSetNats fun d =>
                ↑b * ↑(Networks.GapAugEncode.nodeCount d)) ∧
          ∀ (power : Networks.GapSelected.PowerConstraint),
            Networks.GapSelected.OrdinaryObstructionFor power b ∧
              Networks.GapSelected.ObstructionFor power b ∧
                Networks.GapSelected.PromisedObstructionFor power b ∧
                  Networks.GapSelected.ExpressionObstructionFor power b
```

### [Networks.Manuscript.upper](lean/Networks/AbstractUpper.lean#L28)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
Networks.Manuscript.Upper
```

## Approximation and cut-set results

### [Networks.CutEffective.estimateFor_correct](lean/Networks/CutAlgorithmComplete.lean#L43)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
∀ {G : ℕ → ℕ},
  Computable G →
    Computable (Networks.CutEffective.estimateFor G) ∧
      ∀ (d : Networks.GapAugEncode.Network),
        (Networks.CutEffective.decodeFull d).gainBound (G (Networks.GapAugEncode.nodeCount d)) →
          |↑(Networks.CutEffective.estimateFor G d).val - (Networks.CutEffective.decodeFull d).capacity / Real.log 2| ≤
              ↑(Networks.GapScale.scale (Networks.GapAugEncode.nodeCount d) (G (Networks.GapAugEncode.nodeCount d))) ∧
            |↑(Networks.CutEffective.estimateFor G d).val -
                  (Networks.CutEffective.decodeFull d).averageCapacity / Real.log 2| ≤
              ↑(Networks.GapScale.scale (Networks.GapAugEncode.nodeCount d) (G (Networks.GapAugEncode.nodeCount d)))
```

### [Networks.FullRelayChannel.gaussian_noisy_achievable](lean/Networks/NoisyGaussianCoding.lean#L19)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
∀ {ι : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] (H : Networks.FullRelayChannel ι) {R : ℝ},
  0 ≤ R → (∀ (S : Finset ι), R < (H.gaussianCutExperiment S).score * Real.log 2) → H.achievable R
```

### [Networks.GapSelected.formula_lower](lean/Networks/AbstractFormula.lean#L62)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
∀ {L D : ℕ} (F : Networks.GapSelected.HardFamily L D) (a : Networks.PriceGap.Data L D)
  (g : Networks.GapCore.Gates a F.defect),
  1 < L →
    Networks.GapSelected.CutAgreement F a g →
      ∀ {b : ℚ},
        0 < b →
          ↑b < Networks.GapCore.augmentationGap a F.defect / (96 * Real.log 2) → Networks.GapSelected.FormulaLower b
```

### [Networks.GapSelected.approximation_both_powers_of_heat](lean/Networks/GapPaper.lean#L33)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
Networks.Heat.Comparison →
  ∃ b,
    0 < b ∧
      ∀ (power : Networks.GapSelected.PowerConstraint),
        Networks.GapSelected.OrdinaryObstructionFor power b ∧
          Networks.GapSelected.ObstructionFor power b ∧
            Networks.GapSelected.PromisedObstructionFor power b ∧ Networks.GapSelected.ExpressionObstructionFor power b
```

### [Networks.Manuscript.approximation_of_heat](lean/Networks/Results.lean#L21)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
Networks.Heat.Comparison → Networks.Manuscript.ApproximationTheorem
```

## Operator tests and the matrix construction

### [Networks.Seed.finite_lists](lean/Networks/SeedLists.lean#L98)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
∀ {W : List Bool → Prop},
  REPred W →
    ∃ S C q,
      0 < C ∧
        ∀ (m : ℕ),
          have U := ↑C * (↑m + 2) ^ q;
          ↑(S.tests m).size ≤ U ∧
            Networks.Seed.Formats (S.tests m) ∧
              ∀ (x : Fin m → Bool),
                (W (List.ofFn x) → (S.tests m).Perfect x) ∧
                  (¬W (List.ofFn x) →
                    Networks.Seed.RealViolation (S.tests m) x (1 / (U + 1) ^ 2) ∧
                      Networks.Seed.ComplexViolation (S.tests m) x (1 / (U + 1) ^ 2))
```

### [Networks.MatrixCompile.printable](lean/Networks/MatrixCompilePlan.lean#L10)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
∀ (d k : ℕ) (S : Networks.Seed.Plan), Networks.MatrixSample.Printable d k S
```

### [Networks.MatrixSample.clocks](lean/Networks/MatrixClocks.lean#L41)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
∀ {k : ℕ} {W : List Bool → Prop} (d : ℕ),
  0 < k →
    REPred W →
      ∃ s a V J x x S,
        Networks.MatrixSample.Uniform W s a ∧
          (∀ (n : ℕ) (X : V → Networks.Dove.Mat n), S.Valid X ↔ Networks.MatrixSample.Domain S X) ∧
            (∃ C D,
                0 ≤ C ∧
                  0 ≤ D ∧
                    ∀ (n : ℕ) (X : V → Networks.Dove.Mat n),
                      S.Valid X →
                        Nonempty
                          (Networks.MatrixSample.ClockExtraction s (fun j => X (S.reward j)) (D * √(S.defect X)) C)) ∧
              ∀ (x_1 : Fin d → ℕ → Bool),
                Networks.MatrixSample.Admitted W k x_1 →
                  S.Approaches fun j => Networks.MatrixLowerClock.streamValue (x_1 j)
```

### [Networks.MatrixSample.rank_body](lean/Networks/MatrixClocks.lean#L33)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
∀ {d : ℕ} {K : Set (Fin d → ℝ)},
  0 < d →
    Networks.MatrixAdmission.Enumerated K →
      ∃ V J x x S,
        (∀ (n : ℕ) (X : V → Networks.Dove.Mat n), S.Valid X ↔ Networks.MatrixSample.Domain S X) ∧ S.Realizes K
```

### [Networks.MatrixSample.grid_of_printable](lean/Networks/MatrixRealizes.lean#L47)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
(∀ (S : Networks.Seed.Plan), Networks.MatrixSample.Printable 9 18 S) →
  ∃ V J x x S, S.Realizes Networks.Range.programBody9
```

### [Networks.MatrixSample.grid](lean/Networks/MatrixTheorem.lean#L13)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
∃ V J x x S, S.Realizes Networks.Range.programBody9
```

### [Networks.Manuscript.matrix_instance](lean/Networks/ProofAssembly.lean#L7)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
Networks.Manuscript.MatrixInstance
```

## Power constraints and effective lower bounds

### [Networks.FullRelayChannel.averageAchievable_iff](lean/Networks/EnumRatesCompose.lean#L23)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
∀ {ι : Type} [inst : Fintype ι] (H : Networks.FullRelayChannel ι) {R : ℝ}, H.averageAchievable R ↔ H.achievable R
```

### [Networks.Enum.uniform_enumeration](lean/Networks/EnumStream.lean#L99)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
∃ bits nats,
  Computable bits ∧
    Computable nats ∧
      ∀ (ι : Type) [inst : Fintype ι] (H : Networks.FullRelayChannel ι) (d : Networks.Enum.Table.Net),
        Networks.Enum.Represents d H →
          Networks.Enum.StreamAt bits d (H.capacity / Real.log 2) ∧
            Networks.Enum.StreamAt nats d H.capacity ∧
              Networks.Enum.StreamAt bits d (H.averageCapacity / Real.log 2) ∧
                Networks.Enum.StreamAt nats d H.averageCapacity
```

### [Networks.Enum.network_enumeration](lean/Networks/EnumNetwork.lean#L129)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
∃ bits nats,
  Computable bits ∧
    Computable nats ∧
      ∀ (d : Networks.GapAugEncode.Network),
        have H := (Networks.GapAugEncode.decode d).withDirect d.2.1.val;
        Networks.Enum.StreamAt bits d (H.capacity / Real.log 2) ∧
          Networks.Enum.StreamAt nats d H.capacity ∧
            Networks.Enum.StreamAt bits d (H.averageCapacity / Real.log 2) ∧
              Networks.Enum.StreamAt nats d H.averageCapacity
```

### [Networks.Enum.network_lower_cut](lean/Networks/EnumNetwork.lean#L121)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
REPred fun u => ↑u.2.val < ((Networks.GapAugEncode.decode u.1).withDirect u.1.2.1.val).capacity / Real.log 2
```

### [Networks.ICSum.uniform_enumeration](lean/Networks/ICSumUniform.lean#L13)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
∃ nats bits,
  Computable nats ∧
    Computable bits ∧
      ∀ (p : Networks.ICSum.Input),
        (Networks.ICSum.channel p).sumCapacity = (Networks.ICSum.channel p).averageSumCapacity ∧
          Networks.Enum.StreamAt nats p (Networks.ICSum.channel p).sumCapacity ∧
            Networks.Enum.StreamAt bits p ((Networks.ICSum.channel p).sumCapacity / Real.log 2) ∧
              ∀ (j : ℕ), 0 ≤ (nats (p, j)).val ∧ 0 ≤ (bits (p, j)).val
```

### [Networks.ICSum.enumeration](lean/Networks/ICSum.lean#L18)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
∀ {ι : Type} [inst : Fintype ι] (H : Networks.ScalarIC ι),
  (∀ (i : ι), H.power i = 1) →
    ∀ (u : ℝ),
      u = 1 ∨ u = Real.log 2 →
        H.sumCapacity = H.averageSumCapacity ∧ 0 ≤ H.sumCapacity / u ∧ Networks.LeftCE (H.sumCapacity / u)
```

### [Networks.ScalarIC.region_eq_averageRegion](lean/Networks/ICSumPower.lean#L31)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
∀ {ι : Type} [inst : Fintype ι] (H : Networks.ScalarIC ι), (∀ (i : ι), H.power i = 1) → H.region = H.averageRegion
```

### [Networks.ScalarIC.mem_region_iff_sequential](lean/Networks/ICSumSequence.lean#L54)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
∀ {ι : Type} [inst : Fintype ι] (H : Networks.ScalarIC ι) (R : ι → ℝ),
  R ∈ H.region ↔ H.sequential (fun x u => ∀ (i : ι), (u i).energy ↑(H.power i)) R
```

### [Networks.ScalarIC.mem_averageRegion_iff_sequential](lean/Networks/ICSumSequence.lean#L58)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
∀ {ι : Type} [inst : Fintype ι] (H : Networks.ScalarIC ι) (R : ι → ℝ),
  R ∈ H.averageRegion ↔ H.sequential (fun x u => H.average (Networks.ScalarIC.messages u) fun j => (u j).X) R
```

### [Networks.Manuscript.FixedTopology.printers](lean/Networks/Manuscript.lean#L98)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
Networks.Manuscript.FixedTopology →
  ∀ {u : ℝ},
    Networks.Manuscript.UnitScale u → ∀ (x : ℝ), Networks.Manuscript.Attained u x ↔ ∃ c, Networks.NoUniform.Prints c x
```

### [Networks.ICSum.fixed_users_limits](lean/Networks/ICSumDegrees.lean#L15)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
Networks.Heat.Comparison →
  Networks.Price.PackedBody Networks.Range.programBody9 →
    ∃ n,
      0 < n ∧
        ∀ (u : ℝ),
          u = 1 ∨ u = Real.log 2 →
            ∀ (A : ℝ),
              (∃ c, Networks.NoUniform.Prints c A) ↔
                ∃ H, (∀ (i : Fin n), H.power i = 1) ∧ H.sumCapacity / u = A ∧ H.averageSumCapacity / u = A
```

## No uniform inverse

### [Networks.ICSum.no_inverse](lean/Networks/ICSumNoInverse.lean#L76)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
∀ (u : ℝ),
  u = 1 ∨ u = Real.log 2 →
    ¬∃ build,
        Partrec build ∧
          ∀ (c : Nat.Partrec.Code) (x : ℝ),
            0 < x →
              Networks.NoUniform.Prints c x →
                ∃ p ∈ build (Encodable.encode c), (Networks.ICSum.channel p).sumCapacity / u = x
```

### [Networks.NoUniform.no_bound](lean/Networks/NoUniform.lean#L65)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
¬∃ B,
    Partrec B ∧
      ∀ (c : Nat.Partrec.Code) (x : ℝ), 0 < x → Networks.NoUniform.Prints c x → ∃ b ∈ B (Encodable.encode c), x ≤ ↑b
```

### [Networks.NoUniform.no_uniform_network](lean/Networks/NoUniformNetwork.lean#L89)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
¬∃ build,
    Partrec build ∧
      ∀ (c : Nat.Partrec.Code) (x : ℝ),
        0 < x →
          Networks.NoUniform.Prints c x →
            ∃ d ∈ build (Encodable.encode c), (Networks.NoUniform.physical d).capacity / Real.log 2 = x
```

### [Networks.NoUniform.no_uniform_average_network](lean/Networks/NoUniformNetwork.lean#L95)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
¬∃ build,
    Partrec build ∧
      ∀ (c : Nat.Partrec.Code) (x : ℝ),
        0 < x →
          Networks.NoUniform.Prints c x →
            ∃ d ∈ build (Encodable.encode c), (Networks.NoUniform.physical d).averageCapacity / Real.log 2 = x
```

### [Networks.NoUniform.no_uniform_network_nats](lean/Networks/NoUniformNats.lean#L17)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
¬∃ build,
    Partrec build ∧
      ∀ (c : Nat.Partrec.Code) (x : ℝ),
        0 < x →
          Networks.NoUniform.Prints c x → ∃ d ∈ build (Encodable.encode c), (Networks.NoUniform.physical d).capacity = x
```

### [Networks.NoUniform.no_uniform_average_network_nats](lean/Networks/NoUniformNats.lean#L22)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
¬∃ build,
    Partrec build ∧
      ∀ (c : Nat.Partrec.Code) (x : ℝ),
        0 < x →
          Networks.NoUniform.Prints c x →
            ∃ d ∈ build (Encodable.encode c), (Networks.NoUniform.physical d).averageCapacity = x
```

## Positive gains and the optional branch

### [Networks.Exact.exact_proposition](lean/Networks/ExactEffective.lean#L66)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
∀ {k : ℕ} {T C₀ K : ℝ},
  0 < k →
    0 < T →
      T < 1 / (40 * ↑k) →
        0 ≤ C₀ →
          C₀ ≤ 3 * ↑k * T / 4 →
            0 ≤ K →
              ∃ A,
                0 < A.radius ∧
                  Networks.Exact.CutComputableOn A.U {x | |x - C₀| < A.radius} ∧
                    (∀ (C : ℝ),
                        |C - C₀| < A.radius →
                          AnalyticAt ℝ A.U C ∧ 0 < deriv A.U C ∧ 0 < A.U C ∧ A.U C < 6 * ↑k ^ 2 * T) ∧
                      ∀ (H : Networks.ScalarIC (Fin k)) (r : Fin k → ℝ) (g : ℚ),
                        0 ≤ g →
                          (∀ (i : Fin k), H.power i = 1) →
                            r ∈ H.region →
                              (∀ (i : Fin k), 0 < r i ∧ r i < 3 * T / 4) →
                                |∑ i, r i - C₀| < A.radius →
                                  H.DependencePrice (∑ i, r i) K →
                                    ∃ G,
                                      G.PositiveDyadic ∧
                                        Networks.Exact.Matched A G ∧
                                          (Networks.Exact.channel H G g).capacity =
                                              A.U (∑ i, r i) + Networks.Exact.D ↑g ∧
                                            (Networks.Exact.channel H G g).averageCapacity =
                                                A.U (∑ i, r i) + Networks.Exact.D ↑g ∧
                                              (Networks.Exact.channel H G g).maximalCapacity =
                                                  A.U (∑ i, r i) + Networks.Exact.D ↑g ∧
                                                (Networks.IsComputableReal (Networks.Exact.channel H G g).capacity ↔
                                                  Networks.IsComputableReal H.sumCapacity)
```

### [Networks.Exact.exact_joint](lean/Networks/ExactJoint.lean#L131)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
∀ {k : ℕ} {T C₀ K : ℝ},
  0 < k →
    0 < T →
      T < 1 / (40 * ↑k) →
        0 ≤ C₀ →
          C₀ ≤ 3 * ↑k * T / 4 →
            0 ≤ K →
              ∃ A,
                0 < A.radius ∧
                  Networks.Exact.CutComputableOn A.U {x | |x - C₀| < A.radius} ∧
                    (∀ (C : ℝ),
                        |C - C₀| < A.radius →
                          AnalyticAt ℝ A.U C ∧ 0 < deriv A.U C ∧ 0 < A.U C ∧ A.U C < 6 * ↑k ^ 2 * T) ∧
                      ∀ (H : Networks.ScalarIC (Fin k)) (r : Fin k → ℝ) (g : ℚ),
                        0 < g →
                          (∀ (i : Fin k), H.power i = 1) →
                            r ∈ H.region →
                              (∀ (i : Fin k), 0 < r i ∧ r i < 3 * T / 4) →
                                |∑ i, r i - C₀| < A.radius →
                                  H.DependencePrice (∑ i, r i) K →
                                    ∃ G,
                                      G.PositiveDyadic ∧
                                        Networks.Exact.Matched A G ∧
                                          (Networks.Exact.channel H G g).capacity =
                                              A.U (∑ i, r i) + Networks.Exact.D ↑g ∧
                                            (Networks.Exact.channel H G g).averageCapacity =
                                                A.U (∑ i, r i) + Networks.Exact.D ↑g ∧
                                              (Networks.Exact.channel H G g).maximalCapacity =
                                                  A.U (∑ i, r i) + Networks.Exact.D ↑g ∧
                                                (Networks.Exact.channel H G 0).capacity = A.U (∑ i, r i) ∧
                                                  (Networks.Exact.channel H G 0).averageCapacity = A.U (∑ i, r i) ∧
                                                    (Networks.Exact.channel H G 0).maximalCapacity = A.U (∑ i, r i)
```

### [Networks.Exact.unchanged_off_branch](lean/Networks/ExactJoint.lean#L116)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
∀ {k : ℕ} (H : Networks.ScalarIC (Fin k)) (G : Networks.Exact.Gains k (Fin k)) (g : ℚ),
  (∀ (v : Networks.Exact.Node k (Fin k)),
      v ≠ Networks.Exact.Node.rootBranch →
        (Networks.Exact.channel H G g).source v = (Networks.Exact.channel H G 0).source v) ∧
    (∀ (v u : Networks.Exact.Node k (Fin k)),
        ¬Networks.Exact.branchEdge v u →
          (Networks.Exact.channel H G g).gain v u = (Networks.Exact.channel H G 0).gain v u) ∧
      ∀ (v : Networks.Exact.Node k (Fin k)),
        v ≠ Networks.Exact.Node.branch → (Networks.Exact.channel H G g).sink v = (Networks.Exact.channel H G 0).sink v
```

### [Networks.Exact.relay_inputs](lean/Networks/ExactReceiver.lean#L66)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
∀ (k : ℕ), Networks.Range.RelayInputs k
```

### [Networks.Range.priced_range](lean/Networks/RangeRealization.lean#L64)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
∀ {k : ℕ} {H₀ : Networks.ScalarIC (Fin k)},
  Networks.Range.PricedGrid H₀ →
    Networks.Range.RelayInputs k →
      ∃ w,
        ∀ (u : ℝ),
          u = 1 ∨ u = Real.log 2 →
            ∀ (A : ℝ),
              0 ≤ A →
                Networks.LeftCE A →
                  ∃ H, (w.atRate A).Fits H ∧ H.capacity / u = A ∧ H.averageCapacity / u = A ∧ H.maximalCapacity / u = A
```

## Finite games and graph reduction

### [Networks.Game.effective](lean/Networks/GameEffective.lean#L15)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
Nonempty Networks.Game.Family
```

### [Networks.Packing.effective_graph](lean/Networks/PackingEffectiveGraph.lean#L13)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
∃ n,
  Computable n ∧
    (∀ (e : ℕ), 0 < n e) ∧
      ∃ E,
        Nonempty (Networks.Packing.GraphAccess E) ∧
          (∀ (e : ℕ), Fintype.card (Networks.Packing.Old (Fin (n e)) 32) = n e * (33 * 34)) ∧
            (∀ (e : ℕ) (j : Networks.Packing.Clique (Fin (n e)) 32), Networks.GapCore.cliqueEdges j ⊆ E e) ∧
              (∀ (e : ℕ), Networks.Heat.Bounded (14 * 34 * 33) (E e)) ∧
                ∃ δ,
                  0 < δ ∧
                    (∀ (e : ℕ), Networks.Halts e → Networks.GapCore.Perfect (E e)) ∧
                      ∀ (e : ℕ), ¬Networks.Halts e → Networks.GapCore.Sound (E e) δ
```

### [Networks.Dove.affine](lean/Networks/DoveAffine.lean#L94)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
∀ {d : ℕ} {V J : Type} [inst : Fintype J] (S : Networks.MatrixBody.System d V J) {K : Set (Fin d → ℝ)}
  [inst_1 : Fintype V] [inst_2 : DecidableEq V] [inst_3 : NeZero d],
  K.Nonempty →
    Networks.Dove.SupportBound S K →
      Networks.Dove.Approximates S K →
        (∃ C,
            0 ≤ C ∧
              ∀ (s : Fin d → ℝ),
                (∀ (j : Fin d), 0 ≤ s j) →
                  ∀ (n : ℕ),
                    0 < n →
                      ∀
                        (F :
                          Networks.Dove.Contexts.Occ S.affine.Name (S.affine.softFamily.Outcome S.affine.arity) →
                            Networks.Expansion.Projection.Assignment (Fin n)),
                        Networks.Dove.PVM S.compiled F →
                          ∑ j, s j * Networks.Expansion.Projection.rank (F (S.answer j)) ≤
                            Networks.Dove.supportValue K s / 3 + (∑ j, s j) * C * Networks.Dove.loss S.compiled F) ∧
          ∀ x ∈ K,
            ∀ (ε : ℝ),
              0 < ε →
                ∃ n,
                  0 < n ∧
                    ∃ F,
                      Networks.Dove.PVM S.compiled F ∧
                        Networks.Dove.loss S.compiled F < ε ∧
                          ∀ (j : Fin d), |Networks.Expansion.Projection.rank (F (S.answer j)) - x j / 3| < ε
```

### [Networks.MatrixBody.System.packedBody_of_realizes](lean/Networks/PackingBody.lean#L29)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
∀ {d : ℕ} [NeZero d] {V J : Type} [Fintype V] [inst : Fintype J] [DecidableEq V] (S : Networks.MatrixBody.System d V J)
  {K : Set (Fin d → ℝ)}, S.Realizes K → Networks.Price.PackedBody K
```

### [Networks.Price.priced_grid](lean/Networks/PriceGrid.lean#L120)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
Networks.Heat.Comparison →
  Networks.Price.PackedBody Networks.Range.programBody9 → ∃ k, 0 < k ∧ ∃ H₀, Networks.Range.PricedGrid H₀
```

## Gaussian bounds

### [Networks.Heat.comparison](lean/Networks/HeatComparison.lean#L29)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
Networks.Heat.Comparison
```

### [Networks.Heat.comparison_with_reserve](lean/Networks/HeatComparison.lean#L21)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
∀ (Δ : ℕ),
  1 ≤ Δ →
    ∃ ε,
      0 < ε ∧
        ∀ (l : Networks.CoreScore.Links),
          Networks.Lupin.DraftLinkWindow l →
            Networks.Lupin.physicalXi l ≤ ε ^ 2 →
              Networks.Lupin.physicalT l ≤ ε ^ 4 →
                ∀ (T : ℝ),
                  0 < T →
                    T ≤ 1 / 100 →
                      ∃ K,
                        0 ≤ K ∧
                          Networks.Heat.Window Δ l T
                            (Networks.Lupin.physicalT l * Networks.Lupin.physicalXi l * T ^ 2 / 2048) K
```

### [Networks.Heat.comparison_of_local](lean/Networks/HeatAssembly.lean#L131)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
Networks.Heat.LocalEstimates → Networks.Heat.Comparison
```

### [Networks.FullRelayChannel.capacities_bits_le_size_gain](lean/Networks/CutSource.lean#L152)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
∀ {ι : Type} [inst : Fintype ι] (H : Networks.FullRelayChannel ι) {G : ℕ},
  H.gainBound G →
    H.capacity / Real.log 2 ≤ Real.log (1 + ↑H.nodeCount * ↑G ^ 2) / (2 * Real.log 2) ∧
      H.averageCapacity / Real.log 2 ≤ Real.log (1 + ↑H.nodeCount * ↑G ^ 2) / (2 * Real.log 2)
```

### [Networks.FullRelayChannel.capacities_bits_le_cutSet](lean/Networks/CutSetEstimate.lean#L29)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
∀ {ι : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] (H : Networks.FullRelayChannel ι),
  H.capacity / Real.log 2 ≤ H.cutSetBits ∧ H.averageCapacity / Real.log 2 ≤ H.cutSetBits
```

### [Networks.FullRelayChannel.capacities_bits_le_independent](lean/Networks/CutSetEstimate.lean#L48)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
∀ {ι : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] (H : Networks.FullRelayChannel ι),
  H.capacity / Real.log 2 ≤ H.independentBits + ↑H.nodeCount / 2 ∧
    H.averageCapacity / Real.log 2 ≤ H.independentBits + ↑H.nodeCount / 2
```

## Computability

### [Networks.quarterSum_degree](lean/Networks/Degree.lean#L353)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
Networks.LeftCE (Networks.digitSum Networks.quarterWeights Networks.Halts) ∧
  ¬Networks.IsComputableReal (Networks.digitSum Networks.quarterWeights Networks.Halts) ∧
    Networks.HasRealDegree (Networks.digitSum Networks.quarterWeights Networks.Halts)
      (Networks.setOracle Networks.Halts)
```

### [Networks.leftCE_degree_iff](lean/Networks/CutDegree.lean#L202)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
∀ (g : ℕ →. ℕ),
  (∃ x, Networks.LeftCE x ∧ Networks.HasRealDegree x g) ↔ ∃ P, REPred P ∧ TuringEquivalent (Networks.setOracle P) g
```

### [Networks.NoUniform.prints_iff](lean/Networks/NoUniformNames.lean#L46)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
∀ (x : ℝ), (∃ c, Networks.NoUniform.Prints c x) ↔ 0 ≤ x ∧ Networks.LeftCE x
```

## Earlier signed transfer

### [Networks.Combined.transfer](lean/Networks/Combined.lean#L78)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
∀ {k : ℕ} (H : Networks.ScalarIC (Fin k)) (r : Fin k → ℝ) {K : ℝ},
  (∀ (i : Fin k), H.power i = 1) →
    r ∈ H.region →
      (∀ (i : Fin k), r i ≤ Networks.Parity.d) →
        H.DependencePrice (∑ i, r i) K →
          ∃ m A,
            have R := Networks.Parity.physical H A;
            H.sumCapacity = ∑ i, r i ∧
              R.capacity = Networks.Parity.value m k H.sumCapacity ∧
                R.averageCapacity = R.capacity ∧
                  (Networks.IsComputableReal R.capacity ↔ Networks.IsComputableReal H.sumCapacity)
```
