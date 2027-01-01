import Networks.SeedSigns
import GadgetCompactNames

/-! Compact the names of the emitted rows by their first occurrence. The
numbering comes with an inverse on the active names and preserves the
complete and sound branches of the signed-test promise. -/

namespace Networks.SeedSelector

open SeedSigns
open Turing.MultiTapeTM ComputableInPolyTime
open HaltingLCS.NativeRowSyntax (Table)
open HaltingLCS.NativeRowEmitter (rowEncoding tableEncoding)
open HaltingLCS.NativeLocalTemplates
  (rowNames rowNames_polytime firstIndex firstIndex_spec firstIndex_polytime encPlainWord)

def names (rows : Table) : List ℕ := rows.flatMap rowNames

theorem length_names (rows : Table) : (names rows).length = 3 * rows.length := by
  simp [names, rowNames, List.length_flatMap, List.map_const', Nat.mul_comm]

private theorem names_polytime : ComputableInPolyTime names tableEncoding encPlainWord := by
  exact flatMapWithInput id' (rowNames_polytime.comp (snd tableEncoding rowEncoding))

private theorem name_mem {rows : Table} {r : Triple} (hr : r ∈ rows) :
    r.1 ∈ names rows ∧ r.2.1 ∈ names rows ∧ r.2.2.1 ∈ names rows := by
  exact ⟨List.mem_flatMap.mpr ⟨r, hr, by simp [rowNames]⟩,
    List.mem_flatMap.mpr ⟨r, hr, by simp [rowNames]⟩,
    List.mem_flatMap.mpr ⟨r, hr, by simp [rowNames]⟩⟩

private def rename (f : ℕ → ℕ) (r : Triple) : Triple :=
  (f r.1, f r.2.1, f r.2.2.1, r.2.2.2)

/-- Replace each active name by its first occurrence among the three names per row. -/
def compact (rows : Table) : Table := rows.map (rename (firstIndex (names rows)))

theorem compact_polytime : ComputableInPolyTime compact tableEncoding tableEncoding := by
  let input := encPair tableEncoding rowEncoding
  have h : ComputableInPolyTime (id : Table × Triple → Table × Triple) input input := id'
  have hn := names_polytime.comp h.fst'
  have hi {f : Table × Triple → ℕ} (hf : ComputableInPolyTime f input encNat) :
      ComputableInPolyTime (fun x => firstIndex (names x.1) (f x)) input encNat :=
    unary_to_binary.comp (firstIndex_polytime.comp (hn.prod hf))
  unfold compact rename
  exact mapWithInput id' ((hi h.snd'.fst').prod ((hi h.snd'.snd'.fst').prod
    ((hi h.snd'.snd'.snd'.fst').prod h.snd'.snd'.snd'.snd')))

theorem compact_bound {rows : Table} {r : Triple} (hr : r ∈ compact rows) :
    r.1 < 3 * rows.length ∧ r.2.1 < 3 * rows.length ∧ r.2.2.1 < 3 * rows.length := by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
  obtain ⟨ha, hb, hc⟩ := name_mem hs
  rw [← length_names]
  exact ⟨(firstIndex_spec _ _ ha).1, (firstIndex_spec _ _ hb).1, (firstIndex_spec _ _ hc).1⟩

private theorem defects_rename {N : ℕ} (P : ℕ → Mat N) (f : ℕ → ℕ) (r : Triple) :
    defects P (rename f r) = defects (P ∘ f) r := by
  rcases r with ⟨i, j, k, b⟩
  rfl

/-- Renumbering retains every row occurrence before the table is converted to membership bits. -/
theorem promise_compact {rows : Table} {gap : ℝ} {ok : Prop} (h : Promise rows gap ok) :
    Promise (compact rows) gap ok := by
  let encode := firstIndex (names rows)
  let decode := fun i => (names rows).getD i 0
  have inverse (i : ℕ) (hi : i ∈ names rows) : decode (encode i) = i :=
    (firstIndex_spec _ _ hi).2
  have hdecode {r : Triple} (hr : r ∈ rows) : rename decode (rename encode r) = r := by
    obtain ⟨hi, hj, hk⟩ := name_mem hr
    rcases r with ⟨i, j, k, b⟩
    change (decode (encode i), decode (encode j), decode (encode k), b) = (i, j, k, b)
    rw [inverse i hi, inverse j hj, inverse k hk]
  constructor
  · intro hok
    obtain ⟨N, hN, P, hP, hgood⟩ := h.complete hok
    refine ⟨N, hN, P ∘ decode, fun i => hP (decode i), ?_⟩
    intro r hr t
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    change defects (P ∘ decode) (rename encode s) t = 0
    rw [← defects_rename, hdecode hs]
    exact hgood s hs t
  · intro hnot N hN P hP
    obtain ⟨r, hr, t, ht⟩ := h.sound hnot N hN (P ∘ encode) (fun i => hP (encode i))
    rw [← defects_rename] at ht
    exact ⟨rename encode r, List.mem_map.mpr ⟨r, hr, rfl⟩, t, ht⟩

end Networks.SeedSelector
