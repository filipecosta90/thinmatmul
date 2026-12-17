import RamPortOutput
import RamPortJoin
namespace ThinMatmul.WordRAM.Flat.Registers
open Transpose GroupedRect BatchBuilder
open GroupedRect.Combine GroupedCopies IntegralList
set_option maxHeartbeats 900000

variable {I O J T A : Type} {a w z d x y k r e u v t f b : ℕ}
local instance : DecidableEq (Target d x y k).X :=
  inferInstanceAs (DecidableEq (Combine.Block d x y))

variable {F : ListForm ℤ (Target d x y k) r e} {G : ListForm ℤ (Target d x y k) t f}

structure Wiring (B : Batch F u v) (w : ℕ) where
  first : Wired B.first w
  right : Wired B.right w
  decode : Wired B.decode w

namespace Wiring

def blank : Wiring (empty (d:=d) (x:=x) (y:=y) (z:=k) (u:=u) (v:=v)) 8 where
  first := Wired.ports (Wired.initial _ _) _ _ _
  right := Wired.ports (Wired.initial _ _) _ _ _
  decode := Wired.ports (Wired.initial _ _) _ _ _

def joined {P : Batch F u v} {Q : Batch G u v} (p : Wiring P w) (q : Wiring Q z) (c : ℤ) :
    Wiring (BatchBuilder.append P Q c) (w+z+300) where
  first := (Wired.forked _ _ p.first q.first _ _ _).widen (by omega)
  right := (Wired.forked _ _ p.right q.right _ _ _).widen (by omega)
  decode := Wired.decoder _ _ p.decode q.decode c

def lower {P : Batch F u v} (p : Wiring P w) : Wiring (IntegerGates.lowerBatch P) (w+32) :=
  ⟨p.first.lower,p.right.lower,p.decode.lower⟩

def relax {P : Batch F u v} (p : Wiring P w) (h : w ≤ z) : Wiring P z :=
  ⟨p.first.widen h,p.right.widen h,p.decode.widen h⟩

section
variable (p : J → Piece (Target d x y k)) (C : ∀ j, Batch (p j).list u v)
    (h : ∀ j, Wiring (C j) w)

def merge : (l : List J) → Wiring (buildMap p C l) (8+l.length*(w+300))
  | [] => blank.relax (by simp)
  | j::l => (joined (h j) (merge l) (p j).coefficient).relax
      (by rw [List.length_cons,Nat.succ_mul l.length];omega)

def emit (l : List J) : Wiring (plainMap p C l) (8+l.length*(w+300)+32) :=
  lower (merge p C h l)
end

section
variable [Lean.Grind.CommRing A] {M : ListForm A (Target d x y k) r e}
    (D : Copies.Coordinates ℤ A a) (P : Batch M u v)

def bill (b : ℕ) (N : Network A I O) := Table.ticks N (80*(b+1)*(N.gates.length+10)+4)

def budget (b : ℕ) (a : ℕ) (P : Batch M u v) :=
  bill b P.first + bill b P.right + bill b P.decode.transpose +
    r*(a*a)*(52*(r*(a*a))+128)+16

def project (p : WireNames.bounded b P.first)
    (q : WireNames.bounded b P.right) (o : WireNames.bounded b P.decode) :
    Wiring (BatchBuilder.project D P) (budget b a P) where
  first :=
    (Wired.slab (Table.prepared D P.first p)
      ((FiniteFormula.grid u v).pair (Combine.keys d x y (e*a)))
      (Dense.distinct_pair _ _ FiniteFormula.grid_nd keys_nd)
      (fun i => P.first.output (i.1,(access D i.2).1)) (fun i => (access D i.2).2)).widen
        (by change bill b P.first ≤ _;unfold budget;omega)
  right :=
    (Wired.slab (Table.prepared D P.right q)
      (Schedule.fin (r*(a*a))) (List.nodup_finRange _)
      (fun i => P.right.output (BatchBuilder.source D i)) (digitR D)).widen
        (by change bill b P.right ≤ _;unfold budget;omega)
  decode := by
    have h : WireNames.bounded b P.decode.transpose := by
      unfold WireNames.bounded
      rw [show P.decode.transpose.gates.length = P.decode.gates.length by
        simp only [Network.transpose,List.length_map,List.length_reverse]]
      exact o
    let V := Table.prepared D P.decode.transpose h
    let C := Selectors.beginAt V (fun i => P.decode.transpose.output (BatchBuilder.source D i))
    let U := Selectors.emit (Cells.weights D (multiplier D) (coeff D M))
      (List.finRange (r*(a*a))) C
    exact U.adjoint.widen (by
      change bill b P.decode.transpose + (List.finRange (r*(a*a))).length*(52*(r*(a*a))+128)+16 ≤ _
      rw [List.length_finRange]
      unfold budget
      omega)
end
end Wiring

end ThinMatmul.WordRAM.Flat.Registers
