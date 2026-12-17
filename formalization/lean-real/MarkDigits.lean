import ChainRouteBox
import SeedLabels

/-! Select a matching list of residue keys and the reader word. -/
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 800000

namespace ThinMatmul.LiveChart
open ReaderResidue ReaderPolicy ReaderPolicy.DyadicBlock
open BlockVariance.Reader (Space Word roots)
open BlockVariance (Tuple)
open WindowShear (coordLabels)
section
attribute [local csimp] combine_eq labels_eq
variable {n b : ℕ}

def getWord (K : Type) [Lean.Grind.CommRing K] (ds : List ℕ)
    (hn : 2 ≤ n) (hr : 2^b ≤ n) (ps : List (Shape n)) (k : Residues.Keys ps)
    (w : Tuple (bundle (Dual.alphabet b ds hr) ps)) :
    let D := Dual.alphabet b ds hr
    let l := Dual.make K b ds hn hr (Residues.shapes ps k)
    {q : Word l // (clock l).bits q = raw D ps w ∧
      ∀ y : Space l, coordLabels (roots l) y = q →
        (box D ps ((Residues.split K b ds hn hr ps).put k y)).1 = w} := by
  let D := Dual.alphabet b ds hr
  match ps with
  | [] => exact ⟨(),rfl,fun _ _ => rfl⟩
  | p::ps =>
    let a := ((combine D.moves (bundle D ps)).symm w).1
    let c := ((combine D.moves (bundle D ps)).symm w).2
    let q := getWord K ds hn hr ps k.2 c
    refine ⟨((labels D).symm a,q.val),?_,?_⟩
    · have h := q.property.1
      conv => rhs; rw [← (combine D.moves (bundle D ps)).apply_symm_apply w]
      funext t i
      cases i with
      | zero => simp only [D,raw,Equiv.symm_apply_apply]; rfl
      | succ i =>
        simp only [D,raw,Equiv.symm_apply_apply]
        exact congrFun (congrFun h t) i
    · intro y eq
      obtain ⟨e₁,e₂⟩ := Prod.mk.inj eq
      change combine D.moves (bundle D ps)
        (labels D y.1.1,(box D ps ((Residues.split K b ds hn hr ps).put k.2 y.2)).1) = _
      refine Eq.trans ?_ ((combine D.moves (bundle D ps)).apply_symm_apply w)
      exact congrArg (combine D.moves (bundle D ps))
        (Prod.ext ((congrArg (labels D) e₁).trans ((labels D).apply_symm_apply a)) (q.property.2 y.2 e₂))

def getKeys (b₀ r : ℕ) (hn : 4 ≤ n) (hr : 2^b ≤ n) (short : r ≤ Population.ell n)
    (ts us : List (Fin (stride b b₀))) (eq : ts.length = us.length) :
    {k : Residues.Keys (entries b₀ r hn hr short ts) //
      Residues.shapes (entries b₀ r hn hr short ts) k = entries b₀ r hn hr short us} := by
  match ts,us with
  | [],[] => exact ⟨(),rfl⟩
  | [],_::_ => contradiction
  | _::_,[] => contradiction
  | _::ts,u::us =>
      let z := getKeys b₀ r hn hr short ts us (Nat.succ.inj eq)
      exact ⟨(u,z.val),congrArg (List.cons (entryShape b₀ r hn hr short u (n^92) (n^92)
        le_rfl le_rfl)) z.property⟩

end
end ThinMatmul.LiveChart

