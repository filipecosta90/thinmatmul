import ThinMatmul.PackedBranchCorners

/-!
# The two moves involving the first input

On the first move the quotient lift is replaced on the input.
On the second move the projected inverse is used on the output.
The companion leg retains the monomial lift or ordinary decoder.
Both splits satisfy the same diagonal and agreement identities.
-/
namespace ThinMatmul.PackedBranch.Parallel
open Lean.Grind
open ThinMatmul.ReaderSwap (p a1 apart)
universe u
variable {K : Type u} [CommRing K] {n m u₀ b c a h : Nat}

def plainAt (K : Type u) [CommRing K] (u₀ : Nat) (hm : 0 < m) (size : m*h = b+c) :
    Lift K u₀ m h b c := by
  cases m with
  | zero => omega
  | succ m => exact plainLift K u₀ size

def plainOut (K : Type u) [CommRing K] (u₀ : Nat) (hm : 0 < m) (size : b ≤ m*h) :
    {D : Decoder K u₀ m h b // DLinear D} := by
  cases m with
  | zero => omega
  | succ m => exact ⟨plainDecoder K u₀ size,plain_linear K u₀ size⟩

def firstMove (K : Type u) [CommRing K] (hn : 0 < n) (hh : 0 < h)
    (size : c+a = a1 false n*h) :
    Split K (n+1) (p false n) a (n*h) c h := by
  have hm : 0 < p false n := Nat.lt_trans hn (apart hn)
  have width : p false n*h = n*h+c+a := by rw [p,Nat.add_mul,← size,Nat.add_assoc]
  let D := plainOut K (n+1) hm (show n*h+a ≤ p false n*h by omega)
  refine ⟨hm,width,?_,D.val,D.property⟩
  rw [size]
  exact directionLift K false hn hh

def secondMove (K : Type u) [CommRing K] (hn : 0 < n) (hh : 0 < h)
    (size : b+a = n*h) :
    Split K (n+1) (p true n) a b (a1 true n*h) h := by
  have hm : 0 < p true n := Nat.lt_trans hn (apart hn)
  have width : p true n*h = b+a1 true n*h+a := by rw [p,Nat.add_mul,← size]; omega
  have L := plainAt K (n+1) hm (show p true n*h = b+(a1 true n*h+a) by omega)
  let D : {D : Decoder K (n+1) (p true n) h (b+a) // DLinear D} := by
    rw [size]
    exact ⟨directionDecoder K true hn hh,direction_linear K true hn hh⟩
  exact ⟨hm,width,L,D.val,D.property⟩

end ThinMatmul.PackedBranch.Parallel
