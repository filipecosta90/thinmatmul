import RationalStopTests

/-! Preserve the weighted code itself, every ordered list of retained
prefixes, and the resulting cost under rational score specialization. -/
set_option autoImplicit false
namespace ThinMatmul.RationalStop
open WindowPower WeightedScan Transpose
universe u
variable {K : Type u} [Lean.Grind.CommRing K] {S J : Type} {P t : ℕ} {γ R : ℚ}

noncomputable def asReal (c : Code K γ R t) : Code K (γ:ℝ) (R:ℝ) t where
  w := c.w
  D := c.D
  E := c.E
  C := c.C
  pos := c.pos
  fit := c.fit
  small := c.small
  packet := c.packet
  size := by exact_mod_cast c.size
  cost := c.cost
  inverse good h := c.inverse good (by exact_mod_cast h)

omit [Lean.Grind.CommRing K] in
theorem keys_eq (N : Network K J S) (r : S → ℚ) (t : ℕ) :
    keys N (lift r) t = keys N r t := by
  funext i
  rw [keys,keys,keeps]

theorem scan (N : Network K J S) (r : S → ℚ) (c : Code K γ R t) (B : ℕ) :
    allCost N (lift r) (asReal c) B = allCost N r c B := by
  simp only [allCost,req,costStart,keys_eq]
  rfl

theorem cutoff (N : Network K J S) (r : S → ℚ) (c : Code K γ R t) (B : ℕ) :
    Cutoff.cost (lift r) (γ:ℝ) N (asReal c) B = Cutoff.cost r γ N c B := by
  simp only [Cutoff.cost,scores,scan]

theorem cost [DecidableEq J] [DecidableEq S] (a : Unpadded.Layout J S)
    (fs : List (Layer.Step K S P)) (bs : List (Band S ℚ)) (n : ℕ)
    (c : Code K γ R t) (B : ℕ) :
    Unpadded.cost a fs bs n c B = Unpadded.cost a fs (bs.map real) n (asReal c) B := by
  have eq (b : Band S ℚ) : Unpadded.charge a fs n (asReal c) B (real b) =
      Unpadded.charge a fs n c B b := by
    funext j
    rw [Unpadded.charge,Unpadded.charge,graded,cutoff]
  simp only [Unpadded.cost,List.map_map,Function.comp_def,eq]
  rfl

end ThinMatmul.RationalStop
