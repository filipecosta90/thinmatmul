import ThinMatmul.ReaderPolicyRoomPartition
import ThinMatmul.WindowResetPolicy

/-!
# Window data on the physical product

The global grade is the sum of the digit grades of this window plus
an offset depending on coordinates outside it. Splitting the monomial
coordinates by residue does not affect the grade. All residual parts
have the same number of actions, even if their sizes differ.
-/
namespace ThinMatmul.ReaderPolicy.Residues
open Lean.Grind Std WindowPower ReaderResidue BlockVariance BlockVariance.Reader
open WindowShear DyadicBlock.Dual
universe u v
variable {N : Nat} {K : Type u} [CommRing K]
    {A : Type v} [Field A] [LE A] [LT A] [LawfulOrderLT A]
    [IsLinearOrder A] [OrderedRing A] {Z S : Type} {m : Nat} {D : Digits N m}

def grade (A : Type v) [Field A] [LE A] [LT A] [LawfulOrderLT A]
    [IsLinearOrder A] [OrderedRing A] (D : Digits N m) :
    (ps : List (Shape N)) → Physical D.Labels ps → A
  | [],_ => 0
  | _::ps,z => D.centeredScore A z.1.1 + grade A D ps z.2

variable (K : Type u) [CommRing K]
    (b : Nat) (bands : List Nat) (hn : 2 ≤ N) (hr : 2^b ≤ N)

theorem grade_split (ps : List (Shape N)) (x : Keys ps)
    (j : Space (make K b bands hn hr (shapes ps x))) :
    grade A (alphabet b bands hr) ps ((split K b bands hn hr ps).put x j) =
      centered A (make K b bands hn hr (shapes ps x))
        (coordLabels (roots (make K b bands hn hr (shapes ps x))) j) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    exact congrArg ((alphabet b bands hr).centeredScore A j.1.1 + ·) (ih x.2 j.2)

theorem move_count (ps : List (Shape N)) :
    (moves (make K b bands hn hr ps)).length = ps.length * (perRoot b bands).length := by
  rw [moves,make,List.flatMap_map]
  change (ps.flatMap (fun _ => (alphabet b bands hr).moves)).length = _
  rw [List.length_flatMap,List.map_const',List.sum_replicate_nat,chronological]

def data (ps : List (Shape N)) (z₀ : Z) (zs : Schedule Z) (nd : zs.entries.Nodup)
    (s : ∀ (_ : Z) (x : Keys ps), Setup (make K b bands hn hr (shapes ps x)))
    (offset : Z → A) (e : Iso (Z × Physical (alphabet b bands hr).Labels ps) S)
    (g : S → A) (score : ∀ z i, g (e.run (z,i)) = grade A (alphabet b bands hr) ps i + offset z) :
    WindowData K N ps.length g where
  X := Z × Keys ps
  ref := (z₀,ref ps)
  classes := zs.pair (all ps)
  distinct := Dense.distinct_pair _ _ nd (distinct ps)
  readers x := make K b bands hn hr (shapes ps x.2)
  count x := (make_size _ _ _ _ _ _).trans (count ps x.2)
  part := rename e (outside Z (split K b bands hn hr ps))
  setup x := s x.1 x.2
  common x := by rw [move_count,move_count,count,count]
  offset x := offset x.1
  fixed x j := by
    change g (e.run (x.1,(split K b bands hn hr ps).put x.2 j)) = _
    rw [score,grade_split]

def productData (ps : List (Shape N)) (z₀ : Z) (zs : Schedule Z) (nd : zs.entries.Nodup)
    (s : ∀ (_ : Z) (x : Keys ps), Setup (make K b bands hn hr (shapes ps x)))
    (offset : Z → A) :
    WindowData K N ps.length (fun t : Z × Physical (alphabet b bands hr).Labels ps =>
      grade A (alphabet b bands hr) ps t.2 + offset t.1) :=
  data K b bands hn hr ps z₀ zs nd s offset (Iso.same _) _ (fun _ _ => rfl)

end ThinMatmul.ReaderPolicy.Residues
