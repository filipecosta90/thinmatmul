import ThinMatmul.PanelMarginals

/-!
# Separate scans and their panel interfaces

Both kinds of scan use the same array index conversion. The forward
routine also allows direct reads. In the transpose, a requested
marginal contributes to a layout exactly when its free set matches.
-/

namespace ThinMatmul.Panel
open ThinMatmul.DisjointRecovery Lean.Grind
universe u
variable {D H I : Type} {d B : Nat} {K : Type u} [CommRing K]
  [DecidableEq D] (alpha : Schedule D) (nd : alpha.entries.Nodup)

def separateScanner (d B : Nat) (K : Type u) [CommRing K] : Scanner alpha d B K :=
  let C := digitNetwork alpha nd K
  { forward := fun X j k => ScanCircuit.run C Option.isNone 1 8 d (unlist (X j)) (List.ofFn k)
    backward := fun Y j x => ScanCircuit.reverse C Option.isNone 1 8 d (unlist (Y j)) (List.ofFn x)
    forwardCost := B * ScanCircuit.cost C Option.isNone 1 8 d
    backwardCost := B * ScanCircuit.reverseCost C Option.isNone 1 8 d }

theorem separate_scanner (large : 16^8 ≤ alpha.size) (d B : Nat) :
    (separateScanner alpha nd d B K).Valid (10*d) := by
  let C := digitNetwork alpha nd K
  obtain ⟨hm,hr⟩ := option_letters alpha
  have gap : 16^8 * (C.outputs.entries.countP Option.isNone)^1 ≤ C.inputs.size^1 := by
    change 16^8 * ((options alpha).entries.countP Option.isNone)^1 ≤ alpha.size^1
    simpa [hr] using large
  obtain ⟨cf,hf⟩ := ScanCircuit.forward_matrix C Option.isNone 1 8 d 2
    (Nat.le_of_eq (digit_cost ..)) (by decide) (by decide) hm gap
  obtain ⟨cb,hb⟩ := ScanCircuit.backward C Option.isNone 1 8 d 2 (by decide)
    (Nat.le_of_eq (digit_cost ..)) (by decide) (by decide) hm gap
  refine ⟨Nat.le_trans (Nat.mul_le_mul_left B cf) ?_,
    Nat.le_trans (Nat.mul_le_mul_left B cb) ?_,?_,?_⟩
  · change B * (d * (2 * (alpha.size ^ d * 2))) ≤ _
    grind
  · change B * (5 * d * alpha.size ^ d * 2) ≤ _
    grind
  · intro X i k hk
    have hw : List.ofFn k ∈ WeightedRows.words (options alpha).entries d := by
      rw [← indices_roundtrip]
      exact List.mem_map.mpr ⟨_,indices_cover _ _,rfl⟩
    exact (hf _ _ hw ((marked alpha _).mp hk)).trans (digit_forward ..)
  · intro Y i x
    have hw : List.ofFn x ∈ WeightedRows.words alpha.entries d := by
      rw [← indices_roundtrip]
      exact List.mem_map.mpr ⟨_,indices_cover _ _,rfl⟩
    exact (hb _ _ hw).trans (digit_reverse ..)

omit [DecidableEq D] in
theorem extra_nodup (hd : alpha.entries.Nodup) (d : Nat) :
    (extra alpha d).Nodup := by
  exact (indices_nodup _ (options_nodup _ hd) d).filter _

include nd in
theorem all_fixed (z : D) (X : Word d D → K) (k : Key d D)
    (direct : ∃ x : Word d D, k = fun i => some (x i)) :
    X (fun i => (k i).getD z) = marginal (indices alpha d) X k := by
  obtain ⟨x,rfl⟩ := direct
  have h : ∀ y, clip (free (fun i => some (x i))) y = (fun i => some (x i)) ↔ x = y := by
    intro y
    simp [clip,free,funext_iff,eq_comm]
  dsimp only [Option.getD]
  symm
  refine Eq.trans ?_ ((total_delta _ (indices_nodup alpha nd d) x (X x)).trans
    (ite_eq_left (indices_cover alpha x)))
  apply total_congr
  intro y _
  simp only [h]
  split <;> simp_all

def feed (hs : List H) (y : H → Key d D → K) (C : H → Mask d) (k : Key d D) :=
  total hs (fun h => if free k = compl (C h) then y h k else 0)

include nd in
theorem feed_correct (hs : List H) (y : H → Key d D → K) (C : H → Mask d)
    (half : ∀ h, 2*card (C h) = d) (x : Word d D) :
    dual alpha (feed hs y C) x = total hs (fun h => y h (clip (compl (C h)) x)) := by
  have eq (k : Key d D) :
      (if clip (free k) x = k then feed hs y C k else 0) =
      total hs (fun h => if clip (compl (C h)) x = k then
        y h (clip (compl (C h)) x) else 0) := by
    unfold feed
    split
    · next e =>
      apply total_congr
      intro h _
      by_cases he : free k = compl (C h)
      · simp [← he,e]
      · have ne : clip (compl (C h)) x ≠ k :=
          fun e => he (by rw [← e,free_clip])
        simp [ne,he]
    · next e =>
      symm
      refine Eq.trans ?_ (total_zero hs)
      apply total_congr
      intro h _
      have ne : clip (compl (C h)) x ≠ k :=
        fun h => e (by rw [← h,free_clip])
      simp [ne]
  unfold dual
  simp only [eq]
  rw [exchange (extra alpha d) hs (fun k h => if clip (compl (C h)) x = k then
    y h (clip (compl (C h)) x) else 0)]
  apply total_congr
  intro h _
  rw [total_delta _ (extra_nodup alpha nd d)]
  apply ite_eq_left
  apply List.mem_filter.mpr
  refine ⟨indices_cover ..,_root_.decide_eq_true ?_⟩
  rw [free_clip]
  have := card_compl (C h)
  have := half h
  omega

end ThinMatmul.Panel
