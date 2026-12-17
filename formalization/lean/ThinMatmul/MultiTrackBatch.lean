import ThinMatmul.MultiTracked
import ThinMatmul.LayerSelected

/-! Both the dimension accounting and the coefficient identity use
the same scheduled passive coordinates. -/
namespace ThinMatmul.MultiState
open Lean.Grind ThinMatmul.MultiTensor ThinMatmul.Interpolate ThinMatmul.BatchCanonical
open ThinMatmul.PackedDigit ThinMatmul.BatchRestriction
universe u
variable {K : Type u} [Field K] {s t l L P A I U V W p a b c r d m n : Nat}
  {rest : Fin t → Shape}

theorem positive_axes (z : Fin t → Nat) (h : ∀ i, 0 < z i) :
    0 < (axes t z).length :=
  List.length_pos_of_mem ((axes_mem z (fun _ => 0)).mpr h)

theorem Tracked.withRest (J : SafeBatch L P A I U V W l p a b c r d m n rest)
    (hp : 0 < p) (size : (p+1)*r = b+c+a)
    (q : Fin (m+n-1) → K) (distinct : Function.Injective q)
    (w : Labels l) (S : Selection w d m) :
    let f := selected I V hp size q distinct w S
    let D := remaining K U W rest
    letI : DecidableEq D.X := Classical.typeDecidableEq _
    letI : DecidableEq D.Y := Classical.typeDecidableEq _
    letI : DecidableEq D.Z := Classical.typeDecidableEq _
    Tracked L P A 2 (f.keep (remaining_nd U W rest)) := by
  let D := remaining K U W rest
  letI : DecidableEq D.X := Classical.typeDecidableEq _
  letI : DecidableEq D.Y := Classical.typeDecidableEq _
  letI : DecidableEq D.Z := Classical.typeDecidableEq _
  have nd : D.Distinct := remaining_nd U W rest
  have lx : 0 < D.xs.length := by
    simp only [D,remaining,cross_length,List.length_finRange]
    exact Nat.mul_pos J.upos (Nat.mul_pos J.wpos (positive_axes _ (fun i => (J.positive i).1)))
  have ly : 0 < D.ys.length := by
    simp only [D,remaining,cross_length,List.length_finRange]
    exact Nat.mul_pos J.upos (positive_axes _ (fun i => (J.positive i).2.1))
  have lz : 0 < D.zs.length := by
    simp only [D,remaining,cross_length,List.length_finRange]
    exact Nat.mul_pos J.wpos (positive_axes _ (fun i => (J.positive i).2.2))
  constructor
  · have run := (Layer.Canonical.selectedX J hp size q distinct w S).parallel D.xs nd.1 lx
    exact run.weaken (by simpa [D,remaining,cross_length,axes_length] using J.slotsX) (Nat.le_refl _)
  · have run := (Layer.Canonical.selectedY J hp size q distinct w S).parallel D.ys nd.2.1 ly
    exact run.weaken (by simpa [D,remaining,cross_length,axes_length] using J.slotsY) (Nat.le_refl _)
  · have run := (Layer.Canonical.selectedZ J hp size q distinct w S).parallel D.zs nd.2.2 lz
    exact run.weaken (by simpa [D,remaining,cross_length,axes_length] using J.slotsZ) (Nat.le_refl _)

theorem Tracked.batch (π : Split s l t) (J : SafeBatch L P A I U V W l p a b c r d m n rest)
    (hp : 0 < p) (size : (p+1)*r = b+c+a)
    (q : Fin (m+n-1) → K) (distinct : Function.Injective q)
    (w : Labels l) (S : Selection w d m) :
    Tracked L P A 2 (History.run (.batch (I := I) (U := U) (V := V) (W := W)
      π rest hp size q distinct w S)) := by
  have h := Tracked.withRest J hp size q distinct w S
  have f := Tracked.isolate (K := K) (L := L) (P := P) (A := A) (c := 0)
    (I := I) (U := U) (V := V) (W := W) π (parent l a b r) rest
  have g := Tracked.restore (K := K) (L := L) (P := P) (A := A) (c := 0)
    (I := nextCopies I d m n) (U := U) (V := nextDot V p d n w) (W := W) π (child a b c w) rest
  rw [History.run]
  exact (f.comp h).comp g

end ThinMatmul.MultiState
