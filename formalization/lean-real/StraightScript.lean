import StraightProduce

/-! Instructions for the three substitutions. The initial instruction
has just the two dimensions. Each later one stores a list, its three
plain linear maps and the repetition counts. No instruction accepts
a matrix multiplication circuit or a panel as input. -/
namespace ThinMatmul.Straight
open GroupedCopies (Target)
open IntegralList (ListForm)
open GroupedRect.Combine (Batch)
open IntegerGates (Plain)

local instance {I x y k : Nat} : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (Copy I x y))

inductive Script : Nat → Nat → Nat → Nat → Type 1 where
  | vector (a b : Nat) : Script a b 1 0
  | stage {a b c d N M I x y k r e u v : Nat} (prev : Script a b c d)
    (F : ListForm Int (Target I x y k) r e) (B : Batch F u v)
    (ok : F.multiple id 1) (first : Plain B.first.gates) (right : Plain B.right.gates)
    (out : Plain B.decode.gates) (hi : 0<I) (hx : 0<x) (hk : 0<k) (hu : 0<u) (hv : 0<v)
    (rows : N≤a*x*u) (inner : M≤b*y*v) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    Script N M (c*k) (d+1)

structure Output (a b c : Nat) where
  P : MM a b c
  eq : DecidableEq P.W
  ok : P.Correct

variable {a b c d N M I x y k r e u v : Nat}

def Output.next (p : Output a b c)
    (F : ListForm Int (Target I x y k) r e) (B : Batch F u v)
    (ok : F.multiple id 1) (first : Plain B.first.gates) (right : Plain B.right.gates)
    (out : Plain B.decode.gates) (hi : 0<I) (hx : 0<x) (hk : 0<k) (hu : 0<u) (hv : 0<v)
    (rows : N≤a*x*u) (inner : M≤b*y*v) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    Output N M (c*k) :=
  letI := p.eq
  let hp := positive p.P p.ok ha hb hc
  ⟨plug p.P hp F B hi hx hk hu hv rows inner (Nat.le_refl _),inferInstance,
    (plug_spec p.P p.ok hp F ok B first right out hi hx hk hu hv rows inner (Nat.le_refl _)).1⟩

def Script.emit {a b c d : Nat} : Script a b c d → Output a b c
  | .vector n m => ⟨Bilinear.directCode n m 1,inferInstance,(Bilinear.directCode_spec n m 1).1⟩
  | .stage prev F B ok first right out hi hx hk hu hv rows inner ha hb hc =>
    prev.emit.next F B ok first right out hi hx hk hu hv rows inner ha hb hc

theorem Script.vector_spec (a b : Nat) :
    let P := (Script.vector a b).emit.P
    P.products = a*b ∧ P.work ≤ 10*(a*b) := by
  obtain ⟨_,p,x,y,z⟩ := Bilinear.directCode_spec a b 1
  rw [Nat.mul_one] at p z
  change (Bilinear.directCode a b 1).products = _ ∧ (Bilinear.directCode a b 1).work ≤ _
  exact ⟨p,by unfold Bilinear.work;omega⟩

end ThinMatmul.Straight
