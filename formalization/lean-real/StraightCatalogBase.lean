import StraightSeedCode
import CatalogBase

/-! A finite table indexed by one-factor depths and prime choices.
Its entries carry neither a powered formula nor any powered circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4500
namespace ThinMatmul.BudgetTransfer
open ShortListScale SmoothOrders SingleRun IntegralPlain RunLoans
open GroupedRect.Combine IntegerGates

variable {n q C L d : ℕ} {ρ A : ℝ}

structure FixedSeed (n d I x y k C m : ℕ) where
  seed : Seed n d I x y k C m
  small : seed.Small
  bands : List (WindowPower.Band seed.S ℚ)
  sound : seed.bands = bands.map RationalStop.real

structure CatalogRow (n d C L : ℕ) (ρ : ℝ) where
  trace : Three n d 0
  dims : DimensionsAt ρ L trace
  I : ℕ
  x : ℕ
  y : ℕ
  k : ℕ
  count : I = actualCopies L trace
  rows : x = final L trace 1
  cols : y = final L trace 2
  width : k = final L trace 0
  fits : Fits I x y k
  data : ∀ j : choices n, FixedSeed n d I x y k C (chosen trace j)

abbrev DepthIndex (n : ℕ) := {d : Fin (n^5+1) // Φ n ≤ d.val}

structure Catalog (n C L : ℕ) (ρ : ℝ) where
  large : 513 ≤ n
  time : 2*(3*C+2+1) ≤ n
  reserve : 10504 ≤ L
  lo : 0 ≤ ρ
  hi : ρ ≤ 1
  row : ∀ d : DepthIndex n, CatalogRow n d.val.val C L ρ

theorem BaseSupply.catalog (supply : BaseSupply n C L ρ)
    (hn : 513 ≤ n) (hc : 2*(3*C+2+1) ≤ n) (hk : 10504 ≤ L)
    (lo : 0 ≤ ρ) (hi : ρ ≤ 1) : Nonempty (Catalog n C L ρ) := by
  have each (j : DepthIndex n) : Nonempty (CatalogRow n j.val.val C L ρ) := by
    have h := Nat.le_of_lt_succ j.val.isLt
    obtain ⟨a,dims,fit,seeds⟩ := supply _ j.property h
    have hd : n*Population.r n*Population.ell n ≤ j.val.val := by
      rw [Nat.mul_assoc]
      exact j.property
    obtain ⟨spec,cap,price,_⟩ := order_code a hn (by simp) hd h
    have fixed (i : choices n) : Nonempty
        (FixedSeed n j.val.val (actualCopies L a) (final L a 1) (final L a 2) (final L a 0) C
          (chosen a i)) := by
      obtain ⟨s,hs⟩ := seeds i _ _ (spec i) (cap i) (price i)
      obtain ⟨bs,hbs⟩ := RationalStop.seed s
      exact ⟨s,hs,bs,hbs⟩
    exact ⟨a,dims,_,_,_,_,rfl,rfl,rfl,rfl,fit,fun i => Classical.choice (fixed i)⟩
  exact ⟨hn,hc,hk,lo,hi,fun j => Classical.choice (each j)⟩

noncomputable def catalogCost (L C : ℕ) := max (6*L+4:ℝ) (finalCost C)

structure Realized (n q L : ℕ) (ρ A : ℝ) where
  F : Formula
  valid : IntegralFamily n q 0 L ρ A F
  batch : ∀ u v, q ≤ u*v → {G : Batch F.list u v //
    Plain G.first.gates ∧ Plain G.right.gates ∧ Plain G.decode.gates ∧
    (G.first.cost:ℝ) ≤ (u:ℝ)*v*area F.I F.x F.y*wideFactor n q 0 A ∧
    (G.right.cost:ℝ)+G.decode.cost ≤ area F.I F.x F.y*factor A q}

end ThinMatmul.BudgetTransfer
