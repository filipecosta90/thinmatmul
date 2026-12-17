import ThinMatmul.BatchRestrictionTypes
import ThinMatmul.MultiParallel

/-!
# Ordered batches of convolutions

The Boolean flag selects which reader carries the output coefficient.
The common copy coordinate occurs on all three legs. Only the reader
legs carry the residual dot.
-/

namespace ThinMatmul.BatchCanonical
open Lean.Grind ThinMatmul.MultiTensor ThinMatmul.PackedDigit
open ThinMatmul.BatchRestriction ThinMatmul.Interpolate
universe u
variable {K : Type u} [CommRing K] {s : Nat}

abbrev Held (I s : Nat) := Fin I × (Fin s → Nat)
abbrev Reader (I V s : Nat) := Fin I × Fin V × (Fin s → Nat)

def convolution (flip : Fin s → Bool) (x y z : Fin s → Nat) : K :=
  (List.ofFn (fun i => if (if flip i then x i + z i = y i else x i + y i = z i) then (1 : K) else 0)).prod

def state (K : Type u) [CommRing K] (I V s : Nat) (a b c : Fin s → Nat)
    (flip : Fin s → Bool) : Tensor K where
  X := Held I s
  Y := Reader I V s
  Z := Reader I V s
  xs := cross (List.finRange I) (axes s a)
  ys := cross (List.finRange I) (cross (List.finRange V) (axes s b))
  zs := cross (List.finRange I) (cross (List.finRange V) (axes s c))
  coeff x y z :=
    if x.1 = y.1 ∧ y.1 = z.1 ∧ y.2.1 = z.2.1 then convolution flip x.2 y.2.2 z.2.2
    else 0

theorem state_distinct (I V s : Nat) (a b c : Fin s → Nat) (flip : Fin s → Bool) :
    (state K I V s a b c flip).Distinct :=
  ⟨cross_nodup (List.nodup_finRange _) (axes_nodup _),
    cross_nodup (List.nodup_finRange _) (cross_nodup (List.nodup_finRange _) (axes_nodup _)),
    cross_nodup (List.nodup_finRange _) (cross_nodup (List.nodup_finRange _) (axes_nodup _))⟩

def roots (K : Type u) [CommRing K] (I V s a b r : Nat) :=
  state K I V s (fun _ => a+1) (fun _ => b+r) (fun _ => b+r+a) (fun _ => false)

def nextCopies (I d m n : Nat) := m^d * (I / (T d m n * (m+n-1)^d))

def nextDot (V p d n : Nat) (w : Labels s) :=
  V / (p+1)^s * n^d * p^((List.ofFn w).count 0)

def children (K : Type u) [CommRing K] (I V p a b c d m n : Nat) (w : Labels s) :=
  state K (nextCopies I d m n) (nextDot V p d n w) s (fun _ => a+1)
    (sourceLength a b c ∘ w) (targetLength a b c ∘ w) (fun i => decide (w i = 3))

end ThinMatmul.BatchCanonical
