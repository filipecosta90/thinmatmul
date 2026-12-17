import ChainRouteChild
import LiveOrdered

/-! Read the full digit word into a chosen residue class. The word
controls the labels, leaving the local chart arguments free. -/
namespace ThinMatmul.LiveChart
open ReaderResidue ReaderPolicy ReaderPolicy.DyadicBlock
open BlockVariance.Reader (Space Word roots)
open BlockVariance (Tuple)
open WindowShear (coordLabels)
noncomputable section
variable {n b : ℕ}

theorem prescribe (K : Type) [Lean.Grind.CommRing K] (ds : List ℕ)
    (hn : 2 ≤ n) (hr : 2^b ≤ n) (ps : List (Shape n)) (k : Residues.Keys ps)
    (w : Tuple (bundle (Dual.alphabet b ds hr) ps)) :
    let D := Dual.alphabet b ds hr
    let l := Dual.make K b ds hn hr (Residues.shapes ps k)
    ∃ q : Word l, (clock l).bits q = raw D ps w ∧
      ∀ y : Space l, coordLabels (roots l) y = q →
        (box D ps ((Residues.split K b ds hn hr ps).put k y)).1 = w := by
  let D := Dual.alphabet b ds hr
  induction ps with
  | nil => exact ⟨(),rfl,fun _ _ => rfl⟩
  | cons p ps ih =>
    obtain ⟨⟨a,c⟩,rfl⟩ := (combine D.moves (bundle D ps)).surjective w
    obtain ⟨q,h,h'⟩ := ih k.2 c
    refine ⟨((labels D).symm a,q),?_,?_⟩
    · funext t i
      cases i with
      | zero => simp only [D,raw,Equiv.symm_apply_apply]; rfl
      | succ i =>
        simp only [D,raw,Equiv.symm_apply_apply]
        exact congrFun (congrFun h t) i
    · intro y eq
      obtain ⟨e₁,e₂⟩ := Prod.mk.inj eq
      change combine D.moves (bundle D ps)
        (labels D y.1.1,(box D ps ((Residues.split K b ds hn hr ps).put k.2 y.2)).1) = _
      exact congrArg (combine D.moves (bundle D ps))
        (Prod.ext ((congrArg (labels D) e₁).trans ((labels D).apply_symm_apply a)) (h' y.2 e₂))

theorem entry_keys (b₀ r : ℕ) (hn : 4 ≤ n) (hr : 2^b ≤ n) (short : r ≤ Population.ell n)
    (ts us : List (Fin (stride b b₀))) (eq : ts.length = us.length) :
    ∃ k : Residues.Keys (entries b₀ r hn hr short ts),
      Residues.shapes (entries b₀ r hn hr short ts) k = entries b₀ r hn hr short us := by
  induction ts generalizing us with
  | nil => cases us with
    | nil => exact ⟨(),rfl⟩
    | cons => contradiction
  | cons t ts ih =>
    cases us with
    | nil => contradiction
    | cons u us =>
      obtain ⟨k,h⟩ := ih us (Nat.succ.inj eq)
      exact ⟨(u,k),congrArg (List.cons (entryShape b₀ r hn hr short u (n^92) (n^92)
        le_rfl le_rfl)) h⟩

end
end ThinMatmul.LiveChart
