import RationalStop

/-! Transport every intermediate arithmetic table with its original
order and repeated entries intact. No correctness hypothesis on the
weights or success assumption on a mask is used in this simulation. -/
set_option autoImplicit false
namespace ThinMatmul.RationalStop
open WindowPower WeightedScan Transpose
universe u
variable {K : Type u} [Lean.Grind.CommRing K] {S J : Type} {P t B : ℕ} {γ R : ℚ}
  [DecidableEq J] [DecidableEq S]

theorem layers (N : Network K J S) (r : S → ℚ) (t : ℕ) :
    layer N (lift r) t = layer N r t := by
  funext x j
  induction j with
  | zero => rfl
  | succ j ih => rw [layer,layer,ih,WeightedScan.next,WeightedScan.next,keys_eq]

theorem batch (N : Network K J S) (r : S → ℚ) (c : Code K γ R t) :
    oneBatch N (lift r) (asReal c) = oneBatch N r c := by
  funext X
  simp only [oneBatch,masks,runStart,layers]
  rfl

theorem whole (N : Network K J S) (r : S → ℚ) (c : Code K γ R t) (X : Fin B → List J → K) :
    allBatches N (lift r) (asReal c) X = allBatches N r c X := by
  simp only [allBatches,batchTable,req,batch]
  rfl

theorem evaluate (N : Network K J S) (r : S → ℚ) (c : Code K γ R t)
    (X : Fin B → List J → K) :
    Cutoff.evaluate (lift r) (γ:ℝ) N (asReal c) X = Cutoff.evaluate r γ N c X := by
  have h (x : List S) : ((t:ℝ)*γ ≤ value (lift (Cutoff.score r γ true)) x) ↔
      ((t:ℚ)*γ ≤ value (Cutoff.score r γ true) x) := by
    rw [value_cast]
    exact_mod_cast Iff.rfl
  simp only [Cutoff.evaluate,scores,whole,h]

theorem fill (a : Unpadded.Layout J S) (fs : List (Layer.Step K S P))
    (bs : List (Band S ℚ)) (n : ℕ) (c : Code K γ R t) (X : Fin B → List J → K) :
    Unpadded.fill a fs (bs.map real) n (asReal c) X = Unpadded.fill a fs bs n c X := by
  have each (b : Band S ℚ) : Unpadded.atTime a fs n (asReal c) X (real b) =
      Unpadded.atTime a fs n c X b := by
    funext j
    simp only [Unpadded.atTime,graded,evaluate,stores]
  simp only [Unpadded.fill,List.flatMap_map,each]
  rfl
end ThinMatmul.RationalStop
