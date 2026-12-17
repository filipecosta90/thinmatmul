import RamFlatMeter
import RamFlatReplay

/-! The number of register visits and the bit charge for unpacking
the data of every level. The count here ends at the three component
addition programs and the first-key array. Panel generation, routing
the panels, and replicating these programs are separate tasks. -/
namespace ThinMatmul.WordRAM.Flat
open Straight
open GroupedCopies (Target)
open IntegralList (ListForm)
open GroupedRect.Combine (Batch)
variable {I x y k r e a b c d u v N M : ℕ}

local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (Copy I x y))

namespace Frame

variable (L : Frame I x y k r e u v)

/-- All raw dimensions are charged, even when zero dimensions
would make their product vanish. -/
def size := 1+I+x+y+k+r+e+u+v + L.keys.length +
  L.first.size + L.right.size + L.decode.size

def visits := L.keys.length + L.first.visits + L.right.visits + L.decode.visits

def Bounded (n : ℕ) := L.size ≤ n ∧ L.first.Bounded (2*n+1) ∧
  L.right.Bounded (2*n+1) ∧ L.decode.Bounded (2*n+1)

theorem bounded_of_frozen (F : ListForm Int (Target I x y k) r e) (B : Batch F u v)
    (n : ℕ) (big : (frame F B).size ≤ n) : (frame F B).Bounded n := by
  have lift {X Y : Type} {A : Listing X Y} (h : A.Bounded (2*A.size+1)) (s : A.size ≤ n) :
      A.Bounded (2*n+1) := by
    obtain ⟨inputs,body,outputs⟩ := h
    exact ⟨fun _ h => (inputs _ h).trans_le (by omega),
      fun _ h => (body _ h).trans_le (by omega),
      fun _ h => (outputs _ h).trans_le (by omega)⟩
  unfold size at big
  exact ⟨big,lift (A:=(frame F B).first) (frozen_bound _) (by omega),
    lift (A:=(frame F B).right) (frozen_bound _) (by omega),
    lift (A:=(frame F B).decode) (frozen_bound _) (by omega)⟩

theorem visits_bound : L.visits ≤ 100*L.size^2 := by
  have left : L.first.size+1 ≤ L.size := by unfold size;omega
  have right : L.right.size+1 ≤ L.size := by unfold size;omega
  have out : L.decode.size+1 ≤ L.size := by unfold size;omega
  have key : L.keys.length ≤ L.size := by unfold size;omega
  have one := L.first.visits_bound.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left left 2))
  have two := L.right.visits_bound.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left right 2))
  have three := L.decode.visits_bound.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left out 2))
  have four := key.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  unfold visits
  omega

end Frame

namespace Archive

def size {a b c d : ℕ} : Archive a b c d → ℕ
  | .start _ _ => 1+a+b
  | .step prev L .. => a+b+L.size+prev.size

def visits {a b c d : ℕ} : Archive a b c d → ℕ
  | .start _ _ => 0
  | .step prev L .. => L.visits+prev.visits

def Bounded {a b c d : ℕ} (n : ℕ) : Archive a b c d → Prop
  | .start _ _ => 1+a+b ≤ n
  | .step prev L .. => a ≤ n ∧ b ≤ n ∧ L.Bounded n ∧ Bounded n prev

theorem bounded (s : Script a b c d) (n : ℕ) (le : (extract s).size ≤ n) :
    Bounded n (extract s) := by
  induction s with
  | vector => exact le
  | stage prev F B _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    rw [extract,size] at le
    rw [extract,Bounded]
    exact ⟨by omega,by omega,Frame.bounded_of_frozen _ _ _ (by omega),ih (by omega)⟩

theorem visits_bound (s : Archive a b c d) : s.visits ≤ 100*s.size^2 := by
  induction s with
  | start => exact Nat.zero_le _
  | step prev L _ _ _ _ _ _ _ ih =>
    rw [visits,size]
    refine (Nat.add_le_add L.visits_bound ih).trans ?_
    rw [← mul_add]
    apply Nat.mul_le_mul_left
    apply le_trans (show L.size^2 + prev.size^2 ≤ (L.size+prev.size)^2 by
      nlinarith [Nat.zero_le (L.size*prev.size)])
    exact Nat.pow_le_pow_left (by omega) 2

/-- Charge 128 bit scans per field position per visit. Typed input
and output fields are tuples of at most eight bounded integers. The
additional record pass includes shape headers and copying the keys. -/
def unpackCost (s : Archive a b c d) :=
  128*(2*s.size+1)*(s.size+s.visits)

theorem polynomial (s : Archive a b c d) : s.unpackCost ≤ 40000*(s.size+1)^3 := by
  have v := s.visits_bound
  apply le_trans (Nat.mul_le_mul_left (128*(2*s.size+1)) (Nat.add_le_add_left v s.size))
  nlinarith [Nat.zero_le s.size, Nat.zero_le (s.size^3)]

end Archive
end ThinMatmul.WordRAM.Flat
