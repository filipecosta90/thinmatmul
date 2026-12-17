import ThinMatmul.Universal

/-! An addition program is a list of two-input gates. A reference is zero,
an input or the value of a preceding gate, numbered from zero. References to
unwritten registers read zero. One list of products separates the three
addition programs, independently of the groups and the operation. -/
namespace ThinMatmul.Straight
open Lean.Grind Universal
universe u v w

abbrev Wire (I : Type) := Option (I ⊕ Nat)
abbrev Gate (I : Type) := Bool × Wire I × Wire I

variable {I J O : Type} {U : Type u} {V : Type v} {W : Type w}

def read [Zero U] (x : I → U) (s : List U) : Wire I → U
  | none => 0
  | some (.inl i) => x i
  | some (.inr t) => s[t]?.getD 0

def step [IntModule U] (x : I → U) (s : List U) (g : Gate I) : List U :=
  let a := read x s g.2.1
  let b := read x s g.2.2
  s ++ [if g.1 then a-b else a+b]

structure Add (I O : Type) where
  gates : List (Gate I)
  out : O → Wire I

def Add.eval [IntModule U] (P : Add I O) (x : I → U) (o : O) :=
  read x (P.gates.foldl (step x) []) (P.out o)

structure Bilinear (I J O : Type) where
  W : Type
  wires : Schedule W
  nd : wires.entries.Nodup
  x : Add I W
  y : Add J W
  z : Add W O

namespace Bilinear
variable (P : Bilinear I J O)

def products := P.wires.size

def work := P.x.gates.length + P.y.gates.length + P.products + P.z.gates.length

def eval [IntModule U] [IntModule V] [IntModule W] (μ : Biadditive U V W)
    (x : I → U) (y : J → V) :=
  P.z.eval (fun r => μ.apply (P.x.eval x r) (P.y.eval y r))

def calcZ (x : I → Int) (y : J → Int) :=
  P.z.eval (fun r => P.x.eval x r * P.y.eval y r)

end Bilinear

abbrev Grid (a b : Nat) := Fin a × Fin b
abbrev MM (a b c : Nat) := Bilinear (Grid a b) (Grid b c) (Grid a c)

def Bilinear.Correct {a b c : Nat} (P : MM a b c) : Prop :=
  ∀ x y i, P.calcZ x y i =
    ((List.finRange b).map (fun j => x (i.1,j) * y (j,i.2))).sum

end ThinMatmul.Straight
