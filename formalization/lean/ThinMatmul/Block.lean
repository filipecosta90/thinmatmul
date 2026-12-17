import ThinMatmul.Joint

/-! Three joint calls recover two columns for one block row [A B]. -/

namespace ThinMatmul
open Lean.Grind

universe u

structure Block (s : Nat) (L R : Type) where
  A : Fin s → Fin s → Form L
  B : Fin s → Fin s → Form L
  top : Bool → Fin s → Form R
  bottom : Bool → Fin s → Form R

namespace Block
variable {s : Nat} {L R W : Type} {K : Type u}

inductive Call
  | direct
  | transpose
  | combined
  deriving DecidableEq

def calls : Schedule Call := ⟨[.direct, .transpose, .combined], by intro c; cases c <;> simp⟩

@[simp] theorem size_calls : calls.size = 3 := rfl

/-- In the notation of the paper the top vectors are (x,y) and the bottom
vectors are (u,v). The last call uses the sum A + Bᵀ. -/
def joint (r : Block s L R) : Call → Joint s L R
  | .direct => ⟨r.A, r.top false, r.bottom true⟩
  | .transpose => ⟨fun i j => r.B j i, r.top true, r.bottom false⟩
  | .combined => ⟨fun i j => .add (r.A i j) (r.B j i), r.top true, r.bottom true⟩

def decode (w : Call → Joint.Gate s → W) (i : Fin s) : Bool → Form W
  | false => .add (Joint.forward (w .direct) i) (Joint.backward (w .transpose) i)
  | true => .add
      (.sub (Joint.forward (w .combined) i) (Joint.forward (w .transpose) i))
      (.sub (Joint.backward (w .combined) i) (Joint.backward (w .direct) i))

theorem decode_eval [CommRing K] (r : Block s L R) (x : L → K) (y : R → K)
    (w : Call → Joint.Gate s → W) (p : W → K)
    (hp : ∀ c g, p (w c g) = ((r.joint c).left g).eval x * ((r.joint c).right g).eval y)
    (i : Fin s) (col : Bool) :
    (decode w i col).eval p =
      dot (fun j => (r.A i j).eval x) (fun j => (r.top col j).eval y) +
      dot (fun j => (r.B i j).eval x) (fun j => (r.bottom col j).eval y) := by
  have f (c) := Joint.forward_eval (r.joint c) x y (w c) p (hp c) i
  have b (c) := Joint.backward_eval (r.joint c) x y (w c) p (hp c) i
  cases col with
  | false => simp only [decode, Form.eval, f, b, joint]
  | true =>
    simp only [decode, Form.eval, f, b, joint, dot_add]
    grind

theorem decode_cost (w : Call → Joint.Gate s → W) (i : Fin s) (col : Bool) :
    (decode w i col).cost ≤ 4*s+7 := by
  have h₁ := Joint.forward_cost (w .direct) i
  have h₂ := Joint.backward_cost (w .transpose) i
  have h₃ := Joint.forward_cost (w .combined) i
  have h₄ := Joint.forward_cost (w .transpose) i
  have h₅ := Joint.backward_cost (w .combined) i
  have h₆ := Joint.backward_cost (w .direct) i
  cases col <;> simp only [decode, Form.cost] <;> omega

end Block
end ThinMatmul
