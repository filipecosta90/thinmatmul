import ThinMatmul.LayerProgram
import ThinMatmul.Construction

/-!
# From a first-input program to Construction.Stages

The bill of materials is evaluated before stopping or expansion.
The compiler supplies the cache, grade windows and their coverage,
and preserves the unexpanded bilinear identity.
-/
namespace ThinMatmul.Layer
open Lean.Grind Std ThinMatmul.Copies ThinMatmul.Construction
open ThinMatmul.GradedExpansion.Plan (sumOn)
open ThinMatmul.Transpose (pairing)
attribute [local instance] Semiring.natCast

universe u v
variable {K : Type u} [CommRing K] {A : Type v} [CommRing A] [LE A] [DecidableLE A]
variable {E U S : Type} [CommRing E] [CommRing U] {n g R B d b k r a P : Nat}

structure Ports (E S : Type) (d b k r : Nat) where
  entry : S → XIndex d b
  slot : Fin r → S
  right : Fin r → YIndex d b k → E
  output : YIndex d b k → Fin r → E

namespace Ports
variable (m : Ports E S d b k r)

/-- This assertion speaks only about the original first-input map. -/
def Correct (f : (S → E) → S → E) :=
  ∀ (X : XIndex d b → E) (Y : YIndex d b k → E) (o : YIndex d b k),
    sumOn (List.finRange r) (fun w => m.output o w *
      (f (X ∘ m.entry) (m.slot w) * pairing (schedule d b k).entries (m.right w) Y)) =
    Formula.target o X Y

variable [DecidableEq S] (l : Program E S A P) (n : Nat)

def staged : Staged E S d b k r 1 P (Program.steps l).length where
  plan := Program.plan l n
  entry := m.entry
  slot := m.slot
  right := m.right
  output := m.output
  cache := Program.cache l n
  covers := Program.covers l n

theorem staged_correct {f : (S → E) → S → E} (ok : m.Correct f) (eq : Program.run l = f) :
    (m.staged l n).Correct := by
  intro X Y o
  simp only [staged, Program.evaluation, eq]
  exact ok X Y o

end Ports

structure Sizes (n g R a d b k r : Nat) : Prop where
  copies : 0 < d
  size : 0 < b
  low : 2^(2*n^9) ≤ d*(b*b)*2^loss g R n
  high : d*(b*b) ≤ 2^(2*(n^9+loss g R n))
  crop : k ≤ b
  width : 2^(n^9) ≤ k^2*2^loss g R n
  products : r ≤ d*(b*b)*2^loss g R n
  degree : a ≤ 2^(g*n^2*R)

structure Fits (l : Program E S A P) (n g R B d b : Nat) : Prop where
  layers : l.length ≤ g*n*R
  predecessors : P ≤ 2^(g*n)
  depth : (Program.steps l).length ≤ 2^(g*n)
  total : (Program.steps l).length + l.length ≤ 2^(g*n^2*R)
  bits : ∀ z ∈ l, z.digits.length ≤ B*n^8
  slots : ∀ z ∈ l, z.rows.length ≤ d*(b*b)*2^(g*n^2*R)

variable [DecidableEq S] [LT A] [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A]

def stages (D : Coordinates U E a) (hom : Hom U K) (m : Ports E S d b k r)
    (l : Program E S A P) {f : (S → E) → S → E}
    (ok : m.Correct f) (eq : Program.run l = f)
    (bounds : Sizes n g R a d b k r) (fit : Fits l n g R B d b) : Stages K A n g R B where
  U := U
  E := E
  S := S
  a := a
  d := d
  b := b
  k := k
  r := r
  P := P
  steps := (Program.steps l).length
  D := D
  f := hom
  F := m.staged l n
  ws := Program.windows l n
  tests := Program.tests l
  copies := bounds.copies
  size := bounds.size
  low := bounds.low
  high := bounds.high
  crop := bounds.crop
  width := bounds.width
  products := bounds.products
  degree := bounds.degree
  correct := m.staged_correct l n ok eq
  tracks := Program.tracks l n
  layers := Nat.le_trans (Nat.le_of_eq (Program.windows_size l n)) fit.layers
  cut := Program.cut l n
  predecessors := fit.predecessors
  depth := fit.depth
  bits := by
    intro s hs
    obtain ⟨z,hz,rfl⟩ := Program.test_block l s hs
    exact fit.bits z hz
  slots := by
    intro s hs
    obtain ⟨z,hz,rfl⟩ := Program.test_block l s hs
    exact fit.slots z hz
  testCount := by rw [Program.test_length]; exact fit.total
  cache := Nat.le_of_eq (Program.cache_size l n)

end ThinMatmul.Layer
