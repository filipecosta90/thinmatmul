import ThinMatmulReal
import ThinMatmul.WindowResetRead
import ThinMatmul.ReaderPolicyGroup

/-!
# The shared reader computation over real scores

The coefficient ring of the computation is independent of the
ordered field used to analyze storage. Here q is unrestricted
above. We keep the actual padded number m of slots of the block.
-/
namespace ThinMatmul.ReaderPolicy.DyadicBlock.Budget
open ThinMatmul.RealScores
universe u
variable {K : Type u} [Lean.Grind.CommRing K] {N d b k φ q t : Nat}
    (w : Budget K N d b k)

private theorem decay (params : WideList.Parameters N φ q t d) (m : Nat) :
    ((N^15:Nat):ℝ)*2*(m:ℝ)^t*Real.exp (-(2*(t:ℝ)*BlockVariance.gap ℝ N (2*d))) ≤
      (N:ℝ)^16 * (m:ℝ)^t * Real.exp (-(4*(q:ℝ)/(N:ℝ)^2)) := by
  have hn : (2:ℝ) ≤ N := by exact_mod_cast params.pos
  have hd : (q:ℝ) ≤ (d:ℝ)*t := by exact_mod_cast params.shapes.2.2.1
  have pow : ((N^15:Nat):ℝ)*2 ≤ (N:ℝ)^16 := by
    rw [Nat.cast_pow,pow_succ]
    exact mul_le_mul_of_nonneg_left hn (by positivity)
  refine mul_le_mul (mul_le_mul_of_nonneg_right pow (by positivity))
    (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
  change -(2*(t:ℝ)*(((2*d:Nat):ℝ)/((N:ℝ)*N))) ≤ _
  rw [neg_le_neg_iff,Nat.cast_mul,Nat.cast_ofNat,← mul_div_assoc,pow_two]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

set_option exponentiation.threshold 300 in
theorem reader_block (params : WideList.Parameters N φ q t d) (hk : k ≤ N) :
    ∃ c : w.Packets ℝ t, ∀ (h B : Nat), q ≤ B →
      let m := (w.ports h).size
      w.cost Layer.fieldBias h c B ≤ B*m^t*N^265 ∧
      ∀ X : Fin B → w.Input h t,
        let data := w.fill Layer.fieldBias h c X
        (data.length:ℝ) ≤ (N:ℝ)^16 * (m:ℝ)^t * Real.exp (-(4*(q:ℝ)/(N:ℝ)^2)) ∧
        ∀ (i : Fin B) (z : w.Address h t) (y : K),
          w.fromTable (Layer.fieldBias (A := ℝ)) h X data i z y = w.target h (X i) z * y := by
  obtain ⟨c,hc⟩ := w.generated exponential localBounds params hk
  refine ⟨c,fun h B hb => ?_⟩
  obtain ⟨cost,eval⟩ := hc h B hb
  refine ⟨cost,fun X => ?_⟩
  obtain ⟨size,correct⟩ := eval X
  refine ⟨size.trans ?_,correct⟩
  exact decay params _

set_option exponentiation.threshold 300 in
theorem changing_windows (D : w.Block ℝ) (params : WideList.Parameters N φ q t d) (hk : k ≤ N) :
    ∃ c : w.Packets ℝ t, ∀ (h B : Nat), q ≤ B →
      let m := (w.ports h).size
      D.cost h c B ≤ B*m^t*N^265 ∧
      ∀ X : Fin B → Block.Index w h t → K,
        let data := D.fill h c X
        (data.length:ℝ) ≤ (N:ℝ)^16 * (m:ℝ)^t * Real.exp (-(4*(q:ℝ)/(N:ℝ)^2)) ∧
        ∀ (i : Fin B) (z : Block.Index w (h+1) t) (y : K),
          D.read h X data i z y = D.target h t (X i) z * y := by
  obtain ⟨c,hc⟩ := D.generated exponential localBounds params hk
  refine ⟨c,fun h B hb => ?_⟩
  obtain ⟨cost,eval⟩ := hc h B hb
  refine ⟨cost,fun X => ?_⟩
  obtain ⟨size,correct⟩ := eval X
  refine ⟨size.trans ?_,correct⟩
  exact decay params _

open PackedRestriction (Tag Slot Dimensions)
open PackedBranch (Group Job Dots Shapes batches)

set_option exponentiation.threshold 300 in
/-- A packed group on the common clock. Empty output batches are
inserted only inside the controller. The data and result use the
original ranks and the original convolution positions. -/
theorem packed_reader {s H radix : Nat} {V : Dots}
    {blocks : List (List Job)} {F G : Shapes s} {bs : List PackedHistory.Batch}
    (p : Padding (batches blocks) bs) (g : Group s H blocks V F G)
    (a : Fin 3) (u : Tag (batches blocks) × Slot) (n : Nat) (L : Dimensions)
    (hb : 4 ≤ radix) (params : WideList.Parameters N φ q t d) (hk : k ≤ N) :
    let S := w.atSlot p g a u radix
    ∃ c : S.Packets ℝ t, ∀ (h B : Nat), q ≤ B →
      let m := (w.ports h).size
      S.cost Layer.fieldBias h c B ≤ B*m^t*N^265 ∧
      ∀ data : Fin B → w.Raw blocks h t,
        let X := w.placed p g a u n L h radix t ∘ data
        let table := S.fill Layer.fieldBias h c X
        (table.length:ℝ) ≤ (N:ℝ)^16 * (m:ℝ)^t * Real.exp (-(4*(q:ℝ)/(N:ℝ)^2)) ∧
        ∀ (i : Fin B) (z : w.Address h t) (y : K),
          S.fromTable (Layer.fieldBias (A := ℝ)) h X table i z y =
            w.result p g a u n L h radix t (data i) z * y := by
  obtain ⟨c,hc⟩ := (w.atSlot p g a u radix).reader_block params hk
  refine ⟨c,fun h B hB => ?_⟩
  obtain ⟨cost,eval⟩ := hc h B hB
  refine ⟨cost,fun data => ?_⟩
  exact ⟨(eval (w.placed p g a u n L h radix t ∘ data)).1,
    w.read_group p g a u n L h hb Layer.fieldBias c data⟩

end ThinMatmul.ReaderPolicy.DyadicBlock.Budget
