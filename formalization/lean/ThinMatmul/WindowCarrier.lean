import ThinMatmul.WindowBundleTape
import ThinMatmul.WindowBlockExecution

/-!
# Spare addresses shared by windows with different charts

Put the copy address outside the physical slot. Every window can
then choose a new partition into residue classes. Splitting the
address among the current roots and collecting it again are inverse
permutations. Padding is independent of the chosen partition.
-/
namespace ThinMatmul.WindowPower
open Lean.Grind SpareCopies
universe u
variable {X S : Type} {K : Type u} {r : Nat}

abbrev Carrier (h r : Nat) (S : Type) := addresses h r × S
namespace Carrier
variable (h r : Nat)

def shrink : (d : Nat) → addresses (h+1) d → Option (addresses h d)
  | 0, _ => some ()
  | d+1,j => if ok : j.1.val < h then
      (shrink d j.2).map fun t => (⟨j.1.val,ok⟩,t)
    else none

theorem shrink_live (j : addresses h r) : shrink h r (widen h r j) = some j := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [shrink,widen]
    simp only [Fin.val_castSucc,j.1.isLt,↓reduceDIte,ih]
    rfl

theorem shrink_spare (j : addresses (h+1) r) (s : spare h r j) : shrink h r j = none := by
  induction r with
  | zero => contradiction
  | succ r ih =>
    rw [shrink]
    split
    · rcases s with e|e
      · omega
      · rw [ih _ e]; rfl
    · rfl

def pad [Zero K] (v : Vec K (Carrier h r S)) : Vec K (Carrier (h+1) r S) :=
  fun z => (shrink h r z.1).elim 0 (fun j => v (j,z.2))

def copies (f : Op K S) : Op K (Carrier h r S) :=
  fun v z => f (fun i => v (z.1,i)) z.2

theorem live [Zero K] (v : Vec K (Carrier h r S)) (j : addresses h r) (s : S) :
    pad h r v (widen h r j,s) = v (j,s) := by simp [pad,shrink_live]

theorem inj [Zero K] : Function.Injective (pad (K := K) (S := S) h r) := by
  intro v w eq
  funext z
  exact (live h r v z.1 z.2).symm.trans ((congrFun eq _).trans (live h r w z.1 z.2))

theorem linear [CommRing K] : Linear (pad (K := K) (S := S) h r) := by
  constructor
  · intro v w; funext z
    cases e : shrink h r z.1 <;> simp [pad,e,plus,Semiring.add_zero]
  · intro a v; funext z
    cases e : shrink h r z.1 <;> simp [pad,e,scale,Semiring.mul_zero]

end Carrier

namespace Partition
variable {I : X → Type} (p : Partition S I)

def assemble (F : ∀ x, Op K (I x)) : Op K S :=
  fun v z => F (p.get z).1 (v ∘ p.put (p.get z).1) (p.get z).2

theorem restrict (F : ∀ x, Op K (I x)) (v : Vec K S) (x : X) :
    p.assemble F v ∘ p.put x = F x (v ∘ p.put x) := by
  funext i
  rw [Function.comp_apply,assemble,p.left]

variable [CommRing K] (h : Nat) {axes : X → List (Factor K)}
    (common : ∀ x, digits (axes x) = r)
    (q : Partition S (fun x => coords (axes x)))


def write (x : X) (z : cells h (axes x)) : Carrier h r S :=
  (cast (congrArg (addresses h) (common x)) (unpack h (axes x) z).1,
    q.put x (unpack h (axes x) z).2)

def restore (j : addresses h r) (z : Sigma fun x => coords (axes x)) :
    Sigma fun x => cells h (axes x) :=
  ⟨z.1,position h (axes z.1) (cast (congrArg (addresses h) (common z.1).symm) j) z.2⟩

def padded : Partition (Carrier h r S) (fun x => cells h (axes x)) where
  put := q.write h common
  get z := restore h common z.1 (q.get z.2)
  left x i := by
    change restore h common _ (q.get (q.put x (unpack h (axes x) i).2)) = _
    rw [q.left]
    simp only [restore,write,cast_cast,cast_eq,position_unpack]
  right z := by
    simp only [restore,write,unpack_position,q.right]
    refine Prod.ext ?_ rfl
    exact (show ∀ m (e : m = r) (i : addresses h r),
      cast (congrArg (addresses h) e) (cast (congrArg (addresses h) e.symm) i) = i by
        rintro _ rfl _; rfl) _ (common (q.get z.2).1) z.1

end Partition
end ThinMatmul.WindowPower
