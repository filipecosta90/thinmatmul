import RamPortProject

/-! Integer projection, merging and scalar lowering leave every
postprojection register with an executable bit representation.
The construction needs no register information about the input
algebra networks except for routing their update operands. -/
namespace ThinMatmul.WordRAM.Flat.Registers
open Transpose GroupedRect BatchBuilder
open GroupedRect.Combine GroupedCopies IntegralList
set_option maxHeartbeats 720000

variable {I O J T A : Type} {a w z d x y k r e u v t f : ℕ}

namespace Alloc
def scaled [DecidableEq I] (p : Schedule I) (nd : p.entries.Nodup) (a : Label I) (c : ℤ) :
    Alloc (MergeBatch.scale p nd c) a.fee :=
  ⟨a,Nat.le_add_right ..⟩

def decoded [DecidableEq I] (p : Schedule I) (nd : p.entries.Nodup) (a : Label I)
    {P : Network ℤ (Fin r) I} {Q : Network ℤ (Fin t) I}
    (h : Alloc P w) (j : Alloc Q z) (c : ℤ) :
    Alloc (decoders p nd P Q c) (a.fee+32+(w+a.fee+8)+8+z+8) :=
  adjoint (forked p nd a (adjoint (link h (scaled p nd a c))) (adjoint j) _ _ _)
end Alloc

local instance : DecidableEq (Target d x y k).X :=
  inferInstanceAs (DecidableEq (Combine.Block d x y))

variable {F : ListForm ℤ (Target d x y k) r e} {G : ListForm ℤ (Target d x y k) t f}

structure Three (B : Batch F u v) (w : ℕ) where
  first : Alloc B.first w
  right : Alloc B.right w
  decode : Alloc B.decode w

def base (d x y k u v : ℕ) := 1024*(d+x+y+k+u+v+1)

theorem first_room : (Label.first d x y u v).fee + 64 ≤ base d x y k u v := by
  have := Label.first_fee d x y u v
  unfold base
  omega

theorem right_room : (Label.block d y k).fee + 64 ≤ base d x y k u v := by
  have := Label.block_fee d y k
  unfold base
  omega

theorem decode_room : (Label.block d x k).fee + 64 ≤ base d x y k u v := by
  have := Label.block_fee d x k
  unfold base
  omega

def blank : Three (empty (d:=d) (x:=x) (y:=y) (z:=k) (u:=u) (v:=v)) (base d x y k u v) where
  first := Alloc.relax (Alloc.ports (Alloc.initial _ _ (Label.first d x y u v)) _ _ _)
    ((Nat.add_le_add_left (by decide : 32 ≤ 64) _).trans first_room)
  right := Alloc.relax (Alloc.ports (Alloc.initial _ _ (Label.block d y k)) _ _ _)
    ((Nat.add_le_add_left (by decide : 32 ≤ 64) _).trans right_room)
  decode := Alloc.relax (Alloc.ports (Alloc.initial _ _ (.ord 0)) _ _ _)
    (by rw [Label.ord_fee];unfold base;omega)

def projected [Lean.Grind.CommRing A] {M : ListForm A (Target d x y k) r e}
    (D : Copies.Coordinates ℤ A a) (P : Batch M u v) :
    Three (project D P) (base d x y k u v) where
  first := Alloc.relax (Alloc.ports (Alloc.lifted D P.first (Label.first d x y u v)) _ _ _)
    ((Nat.add_le_add_left (by decide : 32 ≤ 64) _).trans first_room)
  right := Alloc.relax (Alloc.ports (Alloc.lifted D P.right (Label.block d y k)) _ _ _)
    ((Nat.add_le_add_left (by decide : 32 ≤ 64) _).trans right_room)
  decode := Alloc.relax (Alloc.adjoint (Alloc.stacked D.pos _ _ _ _ _
    (Alloc.lifted D P.decode.transpose (Label.block d x k))))
    ((Nat.add_le_add_left (by decide : 32 ≤ 64) _).trans decode_room)

def joined {P : Batch F u v} {Q : Batch G u v} (p : Three P w) (q : Three Q z) (c : ℤ) :
    Three (BatchBuilder.append P Q c) (w+z+2*base d x y k u v) where
  first := Alloc.relax (Alloc.forked _ _ (Label.first d x y u v) p.first q.first _ _ _)
    (by have h := first_room (d:=d) (x:=x) (y:=y) (k:=k) (u:=u) (v:=v); omega)
  right := Alloc.relax (Alloc.forked _ _ (Label.block d y k) p.right q.right _ _ _)
    (by have h := right_room (d:=d) (x:=x) (y:=y) (k:=k) (u:=u) (v:=v); omega)
  decode := Alloc.relax (Alloc.decoded _ _ (Label.block d x k) p.decode q.decode c)
    (by have h := decode_room (d:=d) (x:=x) (y:=y) (k:=k) (u:=u) (v:=v); omega)

def lower {P : Batch F u v} (p : Three P w) : Three (IntegerGates.lowerBatch P) (w+32) :=
  ⟨p.first.lowered,p.right.lowered,p.decode.lowered⟩

def Three.relax {P : Batch F u v} (p : Three P w) (h : w ≤ z) : Three P z :=
  ⟨p.first.relax h,p.right.relax h,p.decode.relax h⟩

section
variable (p : J → Piece (Target d x y k)) (C : ∀ j, Batch (p j).list u v)
    (h : ∀ j, Three (C j) (base d x y k u v))

def merged : (l : List J) → Three (buildMap p C l) ((3*l.length+1)*base d x y k u v)
  | [] => blank.relax (by simp)
  | j::l => (joined (h j) (merged l) (p j).coefficient).relax
      (by simp only [List.length_cons];exact le_of_eq (by ring))

def emitted (l : List J) : Three (plainMap p C l) ((3*l.length+1)*base d x y k u v+32) :=
  lower (merged p C h l)
end

end ThinMatmul.WordRAM.Flat.Registers
