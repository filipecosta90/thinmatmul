import TiltMeshNarrow

set_option autoImplicit false
set_option cleanup.letToHave false
set_option maxHeartbeats 1250000
set_option maxRecDepth 4900
namespace ThinMatmul.IntegralAlgebra.Recover
open VectorBranch
open MultiTensor (Tensor Restriction delta)
open PackedHistory (Batch Rank Active History)
open PackedRestriction (Siblings Node Tree)
open PackedBranch
attribute [local instance high] wired
variable {m P B I Q V D s t d a b c r p n u v : ℕ} {hm : 0 < m}
    {w : Batch} {R : Type} [DecidableEq R]

namespace Direct
def onlyOne {X : Type} [DecidableEq X] {xs : List X} :
    Spread P B d True xs (fun _ : R => xs) (fun _ => (delta (K:=K hm))) := by
  intro I _ h _ one
  let j := fun y : Σ _ : I, On xs => y.2
  have inj : Function.Injective j := by
    rintro ⟨i,x⟩ ⟨k,y⟩ e
    obtain rfl := (one trivial).elim i k
    exact congrArg (Sigma.mk i) e
  exact SeqCode.routed j inj (fun y x => by
    by_cases e : j y = x
    · simp [delta,e,show y.2 = x from e]
    · have bad : y.2.val ≠ x.val := fun eq => e (Subtype.ext eq)
      simp [delta,e,bad])

def sparse (A : Active R w) (size : (p+1)*r = b+c+a)
    (small : (p+3)*(p+1) ≤ P) (height : 2*(p+1) ≤ 2^B) :
    Family P B w.s (PackedBranch.forks (BinarySplit.laws (K hm) size) A) := by
  refine ⟨onlyOne (X:=Interpolate.Digits w.s (a+1)),Spread.all ?_,Spread.all ?_⟩
  · have cnt : (p+2)*b+(c+a) = (p+1)*(b+r) := by
      rw [Nat.mul_add (p+1),size]; ring
    exact narrow A cnt (by omega : (p+1)*r = b+(c+a)) small (BinarySplit.inputMap a b c r)
      (fun _ _ _ => (Bound.input ..).weaken (by omega)) Residue.input
  · have cnt : (p+2)*(b+a)+c = (p+1)*(b+r+a) := by
      rw [Nat.mul_add (p+1),Nat.mul_add (p+1),size]; ring
    exact narrow A cnt (by omega : (p+1)*r = (b+a)+c) small (BinarySplit.outputMap a b c r)
      (fun _ _ _ => (Bound.output ..).weaken height) Residue.output


end Direct
end ThinMatmul.IntegralAlgebra.Recover
