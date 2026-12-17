import ThinMatmul.WindowResetTensor

/-!
# Reading the sum over histories after changes of coordinates

The padded tables are constructed by the same scan as in Block.generated.
The target here is the product of the actual sums over all valid
histories, expressed on physical slots.
-/
namespace ThinMatmul.ReaderPolicy.DyadicBlock.Budget
open Lean.Grind Std BlockVariance BlockVariance.Reader WindowPower
universe u v
variable {K : Type u} [CommRing K] {A : Type v} [Field A] [LE A] [DecidableLE A] [LT A]
    [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A] {N d b k B t : Nat}
    (w : Budget K N d b k) (ps : ∀ bs ∈ w.windows, w.PhysicalPart A bs)

def physicalPolicies : List (WindowData K N w.readers.length (globalGrade A w.readers)) :=
  w.windows.attach.reverse.map fun bs => (ps bs.val bs.property).window

omit [DecidableLE A] in
theorem physical_resets : (w.physicalBlock ps).windows =
    (w.physicalPolicies ps).map WindowData.reset := by
  rw [physicalPolicies,List.map_map]; rfl

def byHistory (h t : Nat) (x : Block.Index w h t → K) :=
  Block.inject w h t (power (Carrier.copies h w.readers.length
    (WindowData.totalMap (w.physicalPolicies ps))) t x)

theorem physical_read (h : Nat) (c : w.Packets A t) (X : Fin B → Block.Index w h t → K)
    (i : Fin B) (z : Block.Index w (h+1) t) (y : K)
    (ind : WindowData.independent (w.physicalPolicies ps))
    (valid : ∀ j, X i j ≠ 0 → WindowData.live (w.physicalPolicies ps) h t j) :
    let D := w.physicalBlock ps
    D.read h X (D.fill h c X) i z y = w.byHistory ps h t (X i) z * y := by
  refine ((w.physicalBlock ps).exact h c X i z y).trans ?_
  rw [Block.target,physical_resets,WindowData.tensor _ _ ind _ _ valid]
  rfl

end ThinMatmul.ReaderPolicy.DyadicBlock.Budget

namespace ThinMatmul.WindowPath
open Lean.Grind Std Layer BlockVariance Population ReaderPolicy.DyadicBlock
universe u v r
variable {K : Type u} [CommRing K] {n φ q t d : Nat}
    {A : Type v} [Field A] [LE A] [DecidableLE A] [LT A] [LawfulOrderLT A]
    [IsLinearOrder A] [OrderedRing A] {I : Type r}

theorem changing_product (hn : 513 ≤ n) (p : WideList.Parameters n φ q t d)
    (ix : List I) (w : I → Budget K n d (Dyadic.level n) (ell n))
    (D : ∀ i, (w i).Block A) (h : I → Nat)
    (z : ∀ i, Budget.Block.Index (w i) (h i+1) t)
    (order : (ix.map (fun i => (w i).bands)).Perm
      (List.replicate 3 (splitBlocks n (Dyadic.level n) (sigma n) (ell n))).flatten) :
    (ix.map fun i => ((D i).paths (h i) t (z i)).length).prod ≤ 2^(3163776*q) := by
  exact dyadic_estimate hn p ix w _ order fun i hd hk => (D i).small (h i) hd hk (z i)

end ThinMatmul.WindowPath
