import ThinMatmul.QuadraticField

/-! Doubling a coordinate basis. The first half is the old basis
and the second half is the old basis multiplied by T. -/
namespace ThinMatmul.Extension
open Lean.Grind ThinMatmul.Copies ThinMatmul.ScanCircuit
universe u v
variable {K : Type u} {E : Type v} [Field K] [Field E] {c : E} {a : Nat}

def trivial (K : Type u) [Field K] : Coordinates K K 1 where
  embed := id
  mul _ _ := rfl
  base _ := 1
  coord _ := id
  add _ _ _ := rfl
  linear _ _ _ := rfl
  expand x := by simp [List.finRange_succ,Semiring.one_mul,Semiring.add_zero]
  index := 0
  retract _ := rfl

namespace Quad
variable (D : Coordinates K E a)

def embed (x : E) : Quad c := ⟨x,0⟩

theorem scale (x : Quad c) (y : E) :
    x * embed y = ⟨x.a*y,x.b*y⟩ := by
  apply ext <;> simp [embed] <;> grind

theorem sum_pair (l : List (Fin a)) (x y : Fin a → E) :
    sumOn l (fun i => (⟨x i,y i⟩ : Quad c)) = ⟨sumOn l x,sumOn l y⟩ := by
  induction l with
  | nil => apply ext <;> simp
  | cons i l ih => rw [sumOn_cons,ih,sumOn_cons,sumOn_cons]; rfl

def splitBase (i : Fin (2*a)) : Quad c :=
  let t := D.base (minor D.pos i)
  if major D.pos i = 0 then ⟨t,0⟩ else ⟨0,t⟩

def splitCoord (i : Fin (2*a)) (x : Quad c) : K :=
  D.coord (minor D.pos i) (if major D.pos i = 0 then x.a else x.b)

theorem expand (x : Quad c) :
    sumOn (List.finRange (2*a))
      (fun i => splitBase D i * embed (D.embed (splitCoord D i x))) = x := by
  rw [← sum_blocks]
  change sumOn (List.finRange a) _ + (sumOn (List.finRange a) _ + 0) = _
  simp only [splitBase,splitCoord,major_combine,minor_combine,scale,
    Fin.ext_iff,↓reduceIte,Semiring.zero_mul,Fin.val_zero,show (1:Nat) ≠ 0 by decide]
  rw [sum_pair,sum_pair,D.expand,D.expand]
  have zero : sumOn (List.finRange a) (fun _ => (0:E)) = 0 := by
    induction List.finRange a <;> simp_all [Semiring.add_zero]
  rw [zero]
  apply ext <;> simp <;> grind

def double (c : E) : Coordinates K (Quad c) (2*a) where
  embed x := embed (D.embed x)
  mul x y := by rw [scale,D.mul]; simp [embed,Semiring.zero_mul]
  base := splitBase D
  coord := splitCoord D
  add i x y := by unfold splitCoord; split <;> apply D.add
  linear i x y := by rw [scale]; unfold splitCoord; split <;> apply D.linear
  expand := expand D
  index := combine 0 D.index
  retract x := by simp [splitCoord,embed,D.retract]

end Quad
end ThinMatmul.Extension
