import Networks.ExactBroadcast

/-! Separated digital books when the optional branch has zero gain. -/

noncomputable section
namespace Networks.Exact

open MeasureTheory Letters.Channel
open Parity (DecodesFamily superpose superpose_norm exists_digital_decoder Rx)
open scoped Classical

/-- The absent branch contributes zero to the digital sink observation. -/
def silentGains {m : ℕ} {ι : Type} (G : Gains m ι) : Gains m ι :=
  {G with branchToSink := 0}

private theorem extend_digital_family {ι : Type} [DecidableEq ι] (s : Finset ι) {v : ι → ℚ} (i : ι)
    (hi : i ∉ s) {ζ R : ℝ} (hζ : 0 < ζ) (hdec : DecodesFamily s v ζ R) :
    ∃ q : ℚ, PosDyadic q ∧ DecodesFamily (insert i s) (Function.update v i q) ζ R := by
  let C := ∑ j ∈ s, |(v j : ℝ)|
  obtain ⟨q, hq, hdom⟩ := exists_large_gain (R := C + R) hζ
  refine ⟨q, hq, ?_⟩
  intro n hn A _ _ _ _ book hb hsep j hj
  have hsplit (a : (i : ι) → A i) :
      superpose (insert i s) (Function.update v i q) book a =
        (q : ℝ) • book i (a i) + superpose s v book a := by
    unfold superpose
    rw [Finset.sum_insert hi, Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (show k ≠ i by rintro rfl; contradiction)]
  obtain ⟨first, hm, hf⟩ := exists_digital_decoder (book i) q _
    ((C + R) * Real.sqrt n) (by exact_mod_cast hq.1.le) (hsep i) (by
      rw [← mul_assoc, ← mul_assoc]
      exact mul_lt_mul_of_pos_right hdom (by positivity))
  have hfirst (a : (i : ι) → A i) (z : Space n) (hz : ‖z‖ ≤ R * Real.sqrt n) :
      first (superpose (insert i s) (Function.update v i q) book a + z) = a i := by
    rw [hsplit, add_assoc]
    apply hf
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (superpose_norm s v book a hb) hz)
  rcases Finset.mem_insert.mp hj with rfl | hj
  · exact ⟨first, hm, hfirst⟩
  obtain ⟨later, hl, hgood⟩ := hdec hn book hb hsep j hj
  refine ⟨fun y => later (y - (q : ℝ) • book i (first y)), ?_, ?_⟩
  · have hbook : Measurable (book i) := measurable_of_finite _
    exact hl.comp (measurable_id.sub ((hbook.comp hm).const_smul (q : ℝ)))
  intro a z hz
  dsimp only
  rw [hfirst a z hz, hsplit, add_assoc, add_sub_cancel_left]
  exact hgood a z hz

private theorem virtual_branch {k : ℕ} {H : ScalarIC (Fin k)} {G : Gains k (Fin k)}
    {ζ R : ℝ} (hζ : 0 < ζ) (hg : DigitalGains H G 0 ζ R) (hG : G.PositiveDyadic) :
    ∃ q : ℚ, let V := {G with branchToSink := q}
      DigitalGains H V 1 ζ R ∧ V.PositiveDyadic := by
  let S := (Finset.univ : Finset (SinkIndex k)).erase none
  have hs : DecodesFamily S (sinkGains G) ζ R := by
    have he : (if (0 : ℚ) = 0 then S else Finset.univ) = S := ite_eq_left rfl
    rw [← he]
    exact @hg.sink
  obtain ⟨q, hq, hfull⟩ := extend_digital_family S none (by simp [S]) hζ hs
  let V := {G with branchToSink := q}
  have hfun : Function.update (sinkGains G) none q = sinkGains V := by
    funext j
    cases j <;> simp [V, sinkGains]
  have huniv : insert none S = Finset.univ := Finset.insert_erase (Finset.mem_univ _)
  rw [huniv, hfun] at hfull
  refine ⟨q, ⟨?_, ?_⟩⟩
  · refine ⟨hg.source, hg.core, @hg.localPair, @hg.allB, hg.commonY, hg.commonJ, @hg.column, ?_⟩
    change DecodesFamily (if (1 : ℚ) = 0 then (Finset.univ : Finset (SinkIndex k)).erase none
      else Finset.univ) (sinkGains V) ζ R
    rw [ite_eq_right (by norm_num : (1 : ℚ) ≠ 0)]
    exact @hfull
  · exact ⟨hG.e, hG.dg, hG.b, hG.l, hG.mu, hG.source, hG.AtoE, hG.AtoHL, hG.BtoHL,
      hG.BtoX, hG.WtoX, hG.WtoY, hG.WtoJ, hG.WtoU, hG.JtoU, hG.BtoU,
      hG.DtoSink, hG.LoutToSink, hG.ZtoSink, hq⟩

private theorem sink_branch_shift {k n : ℕ} (G : Gains k (Fin k)) (q : ℚ)
    (d l : Fin k → Fin k → Space n) (z b : Space n) :
    broadcastToSink {G with branchToSink := q} d l z b =
      broadcastToSink (silentGains G) d l z b + (q : ℝ) • b := by
  let f (J : Gains k (Fin k)) (a : SinkIndex k) :=
    (sinkGains J a : ℝ) •
      (a.elim b fun x => x.elim z fun t => if t.1 then d t.2.1 t.2.2 else l t.2.1 t.2.2)
  let S := (Finset.univ : Finset (SinkIndex k)).erase none
  have hsplit (J : Gains k (Fin k)) :
      broadcastToSink J d l z b = (∑ a ∈ S, f J a) + (J.branchToSink : ℝ) • b :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ (none : SinkIndex k))).symm
  have hrest : (∑ a ∈ S, f {G with branchToSink := q} a) = ∑ a ∈ S, f (silentGains G) a := by
    refine Finset.sum_congr rfl fun a ha => ?_
    cases a with
    | none => simp [S] at ha
    | some a => rfl
  rw [hsplit, hsplit (silentGains G), hrest]
  simp [silentGains]

/-- For an omitted branch, use the existing sink decoder with a fixed
translation corresponding to the unique empty branch word. -/
theorem broadcast_books_zero {k n N : ℕ} {ζ R : ℝ}
    {H : ScalarIC (Fin k)} {G : Gains k (Fin k)} {L : PacketLengths k}
    (B : Parity.Digital.Book N n ζ) (hn : 0 < n) (hζ : 0 < ζ)
    (hg : DigitalGains H G 0 ζ R) (hG : G.PositiveDyadic)
    (hpar : L.privateLen ≤ L.parityLen) (C : BroadcastLabels L 0 N) :
    Nonempty (BroadcastBooks H (silentGains G) n L 0 R) := by
  obtain ⟨q, hq, hV⟩ := virtual_branch hζ hg hG
  obtain ⟨V⟩ := broadcast_books B hn hq hV (by norm_num : (1 : ℚ) ≠ 0) hpar C
  let offset := (q : ℝ) • V.branchBook.send (0 : PayloadBits 0)
  let sink : Rx (L.Message k × PayloadBits 0) n :=
    ⟨fun y => V.sink.read (y + offset), V.sink.meas.comp (measurable_id.add measurable_const)⟩
  refine ⟨⟨V.src, V.aBook, V.bBook, V.wBook, V.jBook, V.dBook, V.lBook, V.zBook, V.branchBook,
    V.root, V.toE, V.pair, V.toX, V.toY, V.toJ, V.peelJ, V.storeU, V.peelU, sink,
    V.root_ok, V.e_ok, V.pair_ok, V.x_ok, V.y_ok, V.j_ok, V.peelJ_ok, V.storeU_ok, V.peelU_ok, ?_⟩⟩
  intro x h z hz
  have hx : x.2 = 0 := by
    funext j
    exact Fin.elim0 j
  dsimp only [sink, offset]
  rw [add_right_comm, ← hx, ← sink_branch_shift]
  exact V.sink_ok x h z hz

end Networks.Exact

#print axioms Networks.Exact.broadcast_books_zero
