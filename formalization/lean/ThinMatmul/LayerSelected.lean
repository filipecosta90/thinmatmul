import ThinMatmul.LayerCanonicalCoordinates
import ThinMatmul.MultiRuns
import ThinMatmul.MultiSafe

/-!
# Two passes suffice for every leg of the canonical batch

The underlying restriction acts only on complete groups of copies
and dots. The outer coordinate changes assign zero to discarded
positions, and therefore require no additional tensor passes.
-/
namespace ThinMatmul.Layer.Canonical
open Lean.Grind ThinMatmul.BatchCanonical ThinMatmul.BatchRestriction
open ThinMatmul.MultiState ThinMatmul.MultiTensor ThinMatmul.ScanCircuit
open ThinMatmul.Interpolate (Selection Labels)
universe u
variable {K : Type u} [Field K] {t L P A I U V W l p a b c r d m n : Nat}
    {rest : Fin t → MultiState.Shape}

theorem sandwich {X Y Z T : Type} {x : List X} {y : List Y} {z : List Z}
    (out : List T) (nx : x.Nodup) (nz : z.Nodup)
    (f : X → Y) (g : Z → T) (hf : Injects x f) (hg : Injects z g)
    {M : Y → Z → K} (h : Runs L P A 2 y z M) :
    letI : DecidableEq Y := Classical.typeDecidableEq _
    letI : DecidableEq T := Classical.typeDecidableEq _
    Runs L P A 2 x out (fun i j => sumOn y (fun k =>
      MultiTensor.delta (f i) k * sumOn z (fun q => M k q * MultiTensor.delta (g q) j))) := by
  letI : DecidableEq Y := Classical.typeDecidableEq _
  letI : DecidableEq T := Classical.typeDecidableEq _
  exact (Runs.wire (c := 0) nx f hf).comp (h.comp (Runs.wire (c := 0) nz g hg))

variable (J : SafeBatch L P A I U V W l p a b c r d m n rest)
    (hp : 0 < p) (size : (p+1)*r = b+c+a)
    (q : Fin (m+n-1) → K) (distinct : Function.Injective q)
    (w : Labels l) (S : Selection w d m)

include J distinct
theorem mapX : Runs L P (I*(a+1)^l) 2 (childX l a I d m n) (rawX l a I d m n)
    (heldMap S q) := by
  let f := Held.pass S q distinct J.npos J.groups a
  exact ⟨.next .start f,
    ⟨True.intro,J.digits,J.order,Held.space S q distinct J.npos J.groups a⟩,
    Nat.le_succ _,fun v i hi => Held.run S q distinct J.npos J.groups i hi v⟩

include hp size

theorem mapY : Runs L P (I*V*(b+r)^l) 2
    (childY I V d m n hp w (Interpolate.sourceLength a b c))
    (rawY l p (b+r) I V d m n) (firstMap S a b c r q) := by
  have hb := Nat.lt_of_lt_of_le J.bpos (Nat.le_add_right b r)
  let B := Reader.input (K := K) hp size hb
  let C := Reader.evaluate q distinct J.mpos d
  let f := Reader.convolution B C hp S J.mpos J.groups J.dots
  let g := Reader.split B hp S J.mpos J.groups J.dots J.npos
  have space := Reader.space B C hp S J.mpos J.groups J.dots J.npos
  have psize := Nat.le_trans (Nat.mul_le_mul_left (p+1) (Nat.le_add_right (b+r) a)) J.split
  exact ⟨.next (.next .start f) g,
    ⟨⟨True.intro,J.digits,J.order,space.1⟩,J.length,psize,space.2⟩,Nat.le_refl _,
    Reader.first_run hp size hb q distinct J.mpos S J.npos J.groups J.dots⟩

theorem mapZ : Runs L P (I*V*(b+r+a)^l) 2
    (childY I V d m n hp w (Interpolate.targetLength a b c))
    (rawY l p (b+r+a) I V d m n) (secondMap S a b c r q) := by
  have hb := Nat.lt_of_lt_of_le J.bpos (Nat.le_add_right b r)
  let B := Reader.output (K := K) hp size hb
  let C := Reader.interpolate q distinct d
  let f := Reader.convolution B C hp S J.mpos J.groups J.dots
  let g := Reader.split B hp S J.mpos J.groups J.dots J.npos
  have space := Reader.space B C hp S J.mpos J.groups J.dots J.npos
  have psize : (p+1)*(b+a+r) ≤ P := by rw [Nat.add_right_comm]; exact J.split
  have e : B.b + B.r = b+r+a := Nat.add_right_comm _ _ _
  dsimp only at space
  rw [e] at space
  exact ⟨.next (.next .start f) g,
    ⟨⟨True.intro,J.digits,J.order,space.1⟩,J.length,psize,space.2⟩,Nat.le_refl _,
    Reader.second_run hp size hb q distinct J.mpos S J.npos J.groups J.dots⟩

theorem selectedX : Runs L P (I*(a+1)^l) 2
    (children K I V p a b c d m n w).xs (roots K I V l a b r).xs
    (selected I V hp size q distinct w S).maps.left :=
  sandwich _ (state_distinct ..).1 (rawX_nd ..) (unpackHeld a) heldRead
    (putX a) readX (mapX J q distinct w S)

theorem selectedY : Runs L P (I*V*(b+r)^l) 2
    (children K I V p a b c d m n w).ys (roots K I V l a b r).ys
    (selected I V hp size q distinct w S).maps.right :=
  sandwich _ (state_distinct ..).2.1 (rawY_nd ..) (unpackReader hp w) readerRead
    (fun _ _ _ _ e => putY hp w e) readY (mapY J hp size q distinct w S)

theorem selectedZ : Runs L P (I*V*(b+r+a)^l) 2
    (children K I V p a b c d m n w).zs (roots K I V l a b r).zs
    (selected I V hp size q distinct w S).maps.out :=
  sandwich _ (state_distinct ..).2.2 (rawY_nd ..) (unpackReader hp w) readerRead
    (fun _ _ _ _ e => putY hp w e) readY (mapZ J hp size q distinct w S)

end ThinMatmul.Layer.Canonical
