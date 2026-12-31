# Selected theorem statements

These are the types printed by Lean in the [declaration inventory](receipts/wave2/snapshot/inventory.txt). Each entry links to the source. The listed axioms include transitive dependencies. The hypotheses displayed in the types are additional mathematical inputs. See [the scope of the proofs](PAPER.md) for what remains to be constructed.

Export SHA256 `e5a5883aaa8d7258e97e1996e092b5e3510ec91e950d2fddb7c6dcc1e3978688`

## Operational transfer for the signed network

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

### [Networks.Combined.fixed_pair](lean/Networks/Combined.lean#L58)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
∀ {I J T : Type} [inst : Fintype J] [inst_1 : Fintype T] [inst_2 : LinearOrder T] (G : Networks.CoreScore.Layout I J T)
  {u K : ℝ},
  1 < Fintype.card T →
    0 < u →
      u < 1 →
        ¬Networks.IsComputableReal u →
          0 ≤ K →
            Networks.CoreScore.AnchorBound G u K →
              Networks.CoreScore.Approaches G u →
                Networks.CoreScore.ComparisonWindow G u →
                  ∃ l a b m A,
                    Networks.Combined.FixedPair (Fintype.card J) (Networks.Combined.users J T) m u a b
                      (Networks.CoreScore.channel G l a b) A (Fintype.card T)
```

### [Networks.Graph.fixed_pair](lean/Networks/Graph.lean#L39)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
∀ {Q V : Type} [inst : Fintype Q] [inst_1 : Fintype V] (S : Networks.Graph.QuestionTest Q V) {u C : ℝ},
  0 < u →
    u < 1 →
      ¬Networks.IsComputableReal u →
        0 ≤ C →
          S.Sound u C →
            S.ExactApproaches u →
              Networks.CoreScore.ComparisonWindow (Networks.Graph.layout S.question S.answer S.forbidden) u →
                ∃ l a b m A,
                  Networks.Combined.FixedPair (Fintype.card (Networks.Graph.Clique Q V))
                    (Networks.Combined.users (Networks.Graph.Clique Q V) (Networks.Graph.Anchor V)) m u a b
                    (Networks.CoreScore.channel (Networks.Graph.layout S.question S.answer S.forbidden) l a b) A
                    (Fintype.card (Networks.Graph.Anchor V))
```

## Computability results independent of the network construction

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

## Positive gains and the capacity range under explicit inputs

### [Networks.Exact.exact_transfer](lean/Networks/Exact.lean#L89)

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
                  (∀ (C : ℝ),
                      |C - C₀| < A.radius →
                        AnalyticAt ℝ A.U C ∧
                          0 < deriv A.U C ∧
                            0 < A.U C ∧
                              A.U C < 6 * ↑k ^ 2 * T ∧
                                (Networks.IsComputableReal (A.U C) ↔ Networks.IsComputableReal C)) ∧
                    ∀ (H : Networks.ScalarIC (Fin k)) (r : Fin k → ℝ) (g : ℚ),
                      (∀ (i : Fin k), H.power i = 1) →
                        r ∈ H.region →
                          (∀ (i : Fin k), 0 < r i ∧ r i < 3 * T / 4) →
                            |∑ i, r i - C₀| < A.radius →
                              H.DependencePrice (∑ i, r i) K →
                                Networks.Exact.ReceiverProofs A H r g →
                                  ∃ G,
                                    G.PositiveDyadic ∧
                                      Networks.Exact.Matched A G ∧
                                        (Networks.Exact.channel H G g).capacity = A.U (∑ i, r i) + Networks.Exact.D ↑g ∧
                                          (Networks.Exact.channel H G g).averageCapacity =
                                              A.U (∑ i, r i) + Networks.Exact.D ↑g ∧
                                            (Networks.IsComputableReal (Networks.Exact.channel H G g).capacity ↔
                                              Networks.IsComputableReal H.sumCapacity)
```

### [Networks.Range.nominal_range](lean/Networks/RangeTransfer.lean#L72)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
∀ {k : ℕ},
  0 < k →
    ∀ {H₀ : Networks.ScalarIC (Fin k)},
      Networks.Range.NominalFamily H₀ →
        Networks.Range.RelayInputs k →
          ∃ w,
            ∀ (u : ℝ),
              u = 1 ∨ u = Real.log 2 →
                ∀ (A : ℝ),
                  0 ≤ A →
                    Networks.LeftCE A →
                      ∃ H,
                        (w.atRate A).Fits H ∧ H.capacity / u = A ∧ H.averageCapacity / u = A ∧ H.maximalCapacity / u = A
```

### [Networks.Paper.halting_instance](lean/Networks/Paper.lean#L35)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
∀ {k : ℕ} {H₀ : Networks.ScalarIC (Fin k)},
  0 < k →
    Networks.Range.CoreFamily H₀ →
      Networks.Range.RelayInputs k →
        ∃ H,
          (Networks.Range.exactWiring H₀).Fits H ∧
            H.capacity / Real.log 2 = Networks.digitSum Networks.quarterWeights Networks.Halts ∧
              ¬Networks.IsComputableReal (H.capacity / Real.log 2) ∧
                Networks.HasRealDegree (H.capacity / Real.log 2) (Networks.setOracle Networks.Halts)
```

### [Networks.Paper.capacity_range_iff](lean/Networks/Paper.lean#L88)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
∀ {k : ℕ} {H₀ : Networks.ScalarIC (Fin k)},
  0 < k →
    Networks.Range.CoreFamily H₀ →
      Networks.Range.RelayInputs k →
        Networks.Paper.OperationalEnumeration →
          ∀ (x : ℝ), (∃ ι _inst H, H.capacity / Real.log 2 = x) ↔ 0 ≤ x ∧ Networks.LeftCE x
```

### [Networks.Paper.degree_classification](lean/Networks/Paper.lean#L57)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
∀ {k : ℕ} {H₀ : Networks.ScalarIC (Fin k)},
  0 < k →
    Networks.Range.CoreFamily H₀ →
      Networks.Range.RelayInputs k →
        Networks.Paper.EnumerableValues →
          ∀ (g : ℕ →. ℕ),
            (∃ ι _inst H, Networks.HasRealDegree (H.capacity / Real.log 2) g) ↔
              ∃ P, REPred P ∧ TuringEquivalent (Networks.setOracle P) g
```

### [Networks.Paper.range_and_degrees](lean/Networks/Paper.lean#L101)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
∀ {k : ℕ} {H₀ : Networks.ScalarIC (Fin k)},
  0 < k →
    Networks.Range.NominalFamily H₀ →
      Networks.Range.RelayInputs k →
        Networks.Paper.OperationalEnumeration →
          (∃ w,
              ∀ (u : ℝ),
                u = 1 ∨ u = Real.log 2 →
                  ∀ (A : ℝ),
                    0 ≤ A →
                      Networks.LeftCE A →
                        ∃ H,
                          (w.atRate A).Fits H ∧
                            H.capacity / u = A ∧ H.averageCapacity / u = A ∧ H.maximalCapacity / u = A) ∧
            (∀ (x : ℝ), (∃ ι _inst H, H.capacity / Real.log 2 = x) ↔ 0 ≤ x ∧ Networks.LeftCE x) ∧
              ∀ (g : ℕ →. ℕ),
                (∃ ι _inst H, Networks.HasRealDegree (H.capacity / Real.log 2) g) ↔
                  ∃ P, REPred P ∧ TuringEquivalent (Networks.setOracle P) g
```

## Direct networks and conditional approximation reductions

### [Networks.GapCore.yes_capacity_eq](lean/Networks/GapOperational.lean#L52)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
∀ {J T : Type} [inst : Fintype J] [inst_1 : Fintype T] [inst_2 : DecidableEq T] [inst_3 : DecidableEq J],
  1 < Fintype.card T →
    ∀ {E : Networks.GapCore.EdgeSet J T},
      Networks.GapCore.Perfect E →
        ∀ (l : Networks.GapCore.Links) (h : Networks.GapCore.Users J T → ℚ),
          (∀ (i : Networks.GapCore.Users J T), 0 < h i ∧ h i < 1) →
            (∀ (i : Networks.GapCore.Users J T), Networks.Gap.gateRate ↑(h i) < Networks.GapCore.target l i) →
              (Networks.Gap.channel (Networks.GapCore.channel E l) h).capacity = Networks.GapCore.benchmark h ∧
                (Networks.Gap.channel (Networks.GapCore.channel E l) h).averageCapacity = Networks.GapCore.benchmark h
```

### [Networks.GapCore.no_capacity_le](lean/Networks/GapOperational.lean#L34)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
∀ {J T : Type} [inst : Fintype J] [inst_1 : Fintype T] [inst_2 : LinearOrder T] [inst_3 : DecidableEq J]
  {E : Networks.GapCore.EdgeSet J T},
  (∀ (j : J), Networks.GapCore.cliqueEdges j ⊆ E) →
    ∀ (l : Networks.GapCore.Links) {η κ δ K θ : ℝ},
      0 ≤ η →
        3 * η ≤ κ →
          0 ≤ K →
            Networks.GapCore.Sound E δ →
              Networks.GapCore.FiniteComparison (Networks.GapCore.channel E l) E (Networks.GapCore.coreTarget l) η κ K →
                ∀ (D : ℕ),
                  (∀ (v : Networks.GapCore.Vertex J T), {e ∈ E | e.1 = v}.card ≤ D) →
                    ∀ (h : Networks.GapCore.Users J T → ℚ),
                      (∀ (i : Networks.GapCore.Users J T), ↑(h i) ∈ Set.Icc 0 1) →
                        (∀ (i : Networks.GapCore.Users J T),
                            Networks.GapCore.target l i - θ ≤ Networks.Gap.gateRate ↑(h i)) →
                          (Networks.Gap.channel (Networks.GapCore.channel E l) h).capacity ≤
                              Networks.GapCore.benchmark h -
                                (η * δ / 4 - θ) * ↑(Fintype.card (Networks.GapCore.Users J T)) / (K + ↑(D + 2) + 5) ∧
                            (Networks.Gap.channel (Networks.GapCore.channel E l) h).averageCapacity ≤
                              Networks.GapCore.benchmark h -
                                (η * δ / 4 - θ) * ↑(Fintype.card (Networks.GapCore.Users J T)) / (K + ↑(D + 2) + 5)
```

### [Networks.GapCore.no_direct_linear_eligible_tables](lean/Networks/GapEligible.lean#L81)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
∀ {slots : ℕ},
  1 < slots →
    ∀ {count : ℕ → ℕ},
      Computable count →
        (∀ (e : ℕ), 0 < count e) →
          ∀ {E : (e : ℕ) → Networks.GapCore.EdgeSet (Fin (count e)) (Fin slots)}
            (U : Networks.GapCore.UniformCore count E),
            Networks.GapCore.DyadicLinks U.links →
              ∀ (lower : ℕ),
                (∀ (e : ℕ), lower ≤ Networks.GapCore.directRelayCount slots (count e) + 2) →
                  (∀ (h : Bool → ℚ),
                      (∀ (b : Bool), Networks.Exact.PosDyadic (h b) ∧ h b < 1) →
                        Nonempty (Networks.GapCore.DirectAccess count E U.links h)) →
                    ∃ a,
                      0 < a ∧
                        ¬∃ estimate,
                            Partrec estimate ∧
                              ∀ (d : Networks.GapCore.DirectData),
                                Networks.GapCore.Eligible (Networks.GapCore.decode slots d) →
                                  lower ≤ Networks.GapCore.directRelayCount slots d.1 + 2 →
                                    ∃ q ∈ estimate d,
                                      |↑q.val - (Networks.GapCore.decode slots d).averageCapacity / Real.log 2| ≤
                                        ↑a * ↑(Networks.GapCore.directRelayCount slots d.1 + 2)
```

### [Networks.GapDecision.no_gain_scale_approximation](lean/Networks/GapDecision.lean#L158)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
∀ {α : Type u_1} [inst : Primcodable α] {build : ℕ → α},
  Computable build →
    ∀ {allowed : α → Prop},
      (∀ (n : ℕ), allowed (build n)) →
        ∀ {nodeCount : α → ℕ} {G : ℕ → ℕ},
          Computable G →
            (∀ (N : ℕ), 1 ≤ G N) →
              (Computable fun n => nodeCount (build n)) →
                (∀ (n : ℕ), 0 < nodeCount (build n)) →
                  ∀ {a : ℚ},
                    0 < a →
                      ∀ {η : ℝ},
                        ↑a < η / (96 * Real.log 2) →
                          ∀ {capacityNats benchmarkNats : α → ℝ} {name : ℕ × ℕ → Capacity.QCode},
                            Computable name →
                              (∀ (n k : ℕ), |↑(name (n, k)).val - benchmarkNats (build n) / Real.log 2| ≤ (1 / 2) ^ k) →
                                (∀ (n : ℕ), Networks.Halts n → capacityNats (build n) = benchmarkNats (build n)) →
                                  (∀ (n : ℕ),
                                      ¬Networks.Halts n →
                                        capacityNats (build n) ≤
                                          benchmarkNats (build n) -
                                            η *
                                                ↑(Networks.GapScale.scale (nodeCount (build n))
                                                    (G (nodeCount (build n)))) /
                                              32) →
                                    ¬∃ estimate,
                                        Partrec estimate ∧
                                          ∀ (i : α),
                                            allowed i →
                                              ∃ q ∈ estimate i,
                                                |↑q.val - capacityNats i / Real.log 2| ≤
                                                  ↑a * ↑(Networks.GapScale.scale (nodeCount i) (G (nodeCount i)))
```

### [Networks.GapDecision.no_saturation_decider](lean/Networks/GapDecision.lean#L139)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
∀ {α : Type u_1} [inst : Primcodable α] {build : ℕ → α},
  Computable build →
    ∀ {capacity benchmark : α → ℝ},
      (∀ (n : ℕ), Networks.Halts n → capacity (build n) = benchmark (build n)) →
        (∀ (n : ℕ), ¬Networks.Halts n → capacity (build n) < benchmark (build n)) →
          ¬∃ test, Partrec test ∧ ∀ (n : ℕ), ∃ b ∈ test (build n), b = true ↔ capacity (build n) = benchmark (build n)
```

## Matrix bounds used for the upper estimate

### [Networks.CutUpper.cut_bits_le_independent_add](lean/Networks/CutUpper.lean#L130)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
∀ {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin m) ℝ),
  K.PosSemidef →
    K.trace ≤ ↑m →
      Networks.CutUpper.gaussianBits (1 + B * K * B.transpose) ≤
        Networks.CutUpper.gaussianBits (1 + B * B.transpose) + ↑m / 2
```

### [Networks.CutUpper.noise_doubling_penalty](lean/Networks/CutUpper.lean#L142)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
∀ {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ},
  S.PosSemidef →
    0 ≤ Networks.CutUpper.gaussianBits (1 + S) - Networks.CutUpper.gaussianBits (1 + (1 / 2) • S) ∧
      Networks.CutUpper.gaussianBits (1 + S) - Networks.CutUpper.gaussianBits (1 + (1 / 2) • S) ≤ ↑n / 2
```

## Earlier vector channel reductions

### [Networks.Vector.support_information](lean/Networks/Vector.lean#L941)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
∀ (H : Capacity.Channel),
  0 < H.d →
    ∀ {a b : ℝ},
      0 ≤ a →
        0 ≤ b → Networks.Vector.support H a b = sSup ((fun x => a * x.1 + b * x.2) '' Networks.Vector.information H)
```

### [Networks.Vector.oneBit_iff](lean/Networks/Vector.lean#L1024)

Axioms used  `Classical.choice`, `Quot.sound`, `propext`

```text
∀ (H : Capacity.Channel),
  0 < H.d →
    ∀ {a : ℝ},
      Networks.Vector.oneBit H a ↔
        (∀ x ∈ Networks.Vector.information H, x.1 + x.2 ≤ Real.log 2) ∧
          (∀ (ε : ℝ), 0 < ε → ∃ x ∈ Networks.Vector.information H, Real.log 2 - ε ≤ x.1 + x.2) ∧
            Networks.Vector.stable H (Real.log 2) a
```
