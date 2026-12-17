import ThinMatmul.MultiPlan
import ThinMatmul.LayerConstruction

/-! Relating an implementation of the first map to the cutoff proof.
The other two maps are taken from the same formula. -/
namespace ThinMatmul.MultiState
open Lean.Grind Std ThinMatmul.MultiTensor ThinMatmul.MultiTerminal ThinMatmul.Layer
open ThinMatmul.Copies (XIndex Coordinates Hom)
attribute [local instance] Semiring.natCast
universe u v
variable {E : Type} [Field E] {n g R B d b k a : Nat}

structure Implementation (r : Rank (copies E d b k)) (n g R B : Nat) where
  S : Type
  [eqS : DecidableEq S]
  P : Nat
  code : List (Action E S P)
  entry : S → XIndex d b
  slot : Fin r.terms → S
  runs : ∀ X w, Sequence.apply code (X ∘ entry) (slot w) = first r X w
  budget : Sequence.Budget code n g R B d b

variable {K : Type u} [CommRing K] {U : Type} [CommRing U]
  {A : Type v} [Field A] [LE A] [DecidableLE A] [LT A] [LawfulOrderLT A] [IsLinearOrder A]
  [OrderedRing A]

attribute [instance] Implementation.eqS

def Implementation.compile {r : Rank (copies E d b k)} (i : Implementation r n g R B)
    (D : Coordinates U E a) (hom : Hom U K) (sizes : Sizes n g R a d b k r.terms)
    (hn : 256 ≤ n) (hg : 0 < g) (hB : 0 < B) (small : B ≤ n) (hr : 0 < R) (mesh : R ≤ n) :
    Construction.Stages K A n g R B :=
  Sequence.construct fieldBias i.code D hom (ports r i.entry i.slot)
    (ports_correct r i.entry i.slot _ i.runs) sizes hn hg hB small hr mesh i.budget

theorem normalize (A : Type v) [Field A] [LE A] [LT A] [LawfulOrderLT A] [IsLinearOrder A]
    [OrderedRing A] (hB : 0 < B) (hn : 0 < n) :
    ∃ scale : A, scale*((2*B*n^2:Nat):A) = 1 := by
  have h := OrderedRing.pos_natCast_of_pos (R := A) _
    (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) hB) (Nat.pow_pos hn : 0 < n^2))
  refine ⟨((2*B*n^2:Nat):A)⁻¹,?_⟩
  rw [CommSemiring.mul_comm,Field.mul_inv_cancel (by grind)]

end ThinMatmul.MultiState
