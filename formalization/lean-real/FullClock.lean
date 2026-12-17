import FullMachine

/-! The charged search accepts the same guard on exactly the same
program. The degree is independent of the varying scale. -/
set_option autoImplicit false
set_option maxRecDepth 6300
set_option maxHeartbeats 1300000
namespace ThinMatmul.Cascade.Compile.Guarded
open BudgetTransfer ShortListScale Filter
open IntegerScale (child child_eq)
variable {n i j N t L D : ℕ}



theorem generated_clock (ht : 2 ≤ t) (hl : 184921 ≤ L) :
    ∃ k d : ℕ, ∃ A C D : ℝ, 1 ≤ C ∧ A = catalogCost L (Flat.scaleCost L) + 2 ∧
      ∀ᶠ n : ℕ in atTop, ∃ c : Scales n t L d,
        ∀ ρ x : ℝ, 1/(t:ℝ) ≤ ρ → ρ ≤ 1-1/(t:ℝ) → 3*(n:ℝ)*Φ n ≤ x →
          let q := SharpBoundary.quotient L D n x
          let H := factor (A+42) (Φ n)
          let a := rows ρ x
          let b := cols ρ x
          (q:ℝ) ≤ x/n ∧ ∀ K W R : ℕ,
              (K:ℝ) ≤ (2:ℝ)^(κ ρ*x-(1+3*C)*q) → vol x*H ≤ W →
              vol x*(1+H*savingFactor n q) ≤ R →
                ∃ p, (c.search a b K W R).1 = some p ∧
                  (paid c.clock a b K W R).1 = some p ∧ c.bill a b K W R ≤ (a*b+2)^k := by
  obtain ⟨d,ready⟩ := scales_ready ht hl
  obtain ⟨_,A,C,D,cp,ca,h⟩ := seeded_bits ht hl
  obtain ⟨k,bound⟩ := Scales.bound L d
  refine ⟨k,d,A,C,D,cp,ca,?_⟩
  filter_upwards [ready,h] with n c hx
  refine ⟨c,?_⟩
  intro ρ x lo hi big
  obtain ⟨high,ok⟩ := hx.2 ρ x lo hi big (c.inputs _)
  dsimp only
  refine ⟨high,?_⟩
  intro K W R width work count
  obtain ⟨p,v,e,_⟩ := ok K W R width work count
  have eq : (c.search (rows ρ x) (cols ρ x) K W R).1 = some p := congrArg Prod.fst e
  have hn : 513 ≤ n := c.top.large
  have u := child_eq (show 0 < n by omega)
  have hm : 513 ≤ child n := c.mid.large
  have v' : child (child n) = s (s n) := (child_eq (show 0 < child n by omega)).trans
    (congrArg s u)
  have fit := target_fit (ρ:=ρ) (M:=c.clock) (n:=n) rfl u v' (by omega) big
  exact ⟨p,eq,(c.correct ..).symm.trans eq,bound c _ _ _ _ _ (side_pos ..) (side_pos ..) fit⟩

end ThinMatmul.Cascade.Compile.Guarded
