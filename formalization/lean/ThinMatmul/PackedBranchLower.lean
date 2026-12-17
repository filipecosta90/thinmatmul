import ThinMatmul.PackedBranchDecode
import ThinMatmul.ReaderResidueOrdinary

/-!
# The lower triangular input and linearity of the ordinary decoder

The class coordinates at one residue are exactly the lower matrix
on the ordinary polynomials and the reversed quotient. The decoder
is linear because it inverts the projection of the ordinary block.
-/
namespace ThinMatmul.PackedBranch.Parallel
open Lean.Grind ThinMatmul.PolynomialSplit ThinMatmul.ReaderResidue
open ThinMatmul.ReaderSwap (p a1 firstInv firstDiag first_left first_right project
  atPivot synthesis lower lowerInv coeff directions)
universe u
variable {K : Type u} [CommRing K] {h n m : Nat} {s : Bool}

def chunk (s : Bool) (r : Fin h) (f : RowsAt K (n+1) (p s n+1))
    (hf : Bound (n*h) f) (z : Quotients K (n+1)) : ReaderSwap.Child K s n :=
  (⟨fun i => samples r (f i),fun i j => sample_short r (hf i j)⟩,request s z r)

theorem input_evaluation (hn : 0 < n) (hh : 0 < h)
    (f : RowsAt K (n+1) (p s n+1)) (hf : Bound (n*h) f)
    (z : Quotients K (n+1)) (r : Fin h) :
    lower hn (chunk s r f hf z) =
      coordinates hn (gather s r (ordinary h f + send s hh z)) := by
  let x := chunk s r f hf z
  have e : gather s r (ordinary h f + send s hh z) =
      ReaderSwap.pack (lower hn x).1.val (lower hn x).2 := by
    rw [ReaderSwap.lower_realizes]
    funext q k
    have ord := congrFun (congrFun (samples_U r (f q.1)) q.2) k.val
    have sendEq := congrFun (congrFun (unweave hh
      (fun t => localLift (request s z t)) r q.1) q.2) k.val
    rw [localLift,ReaderSwap.row,dite_eq_left k.isLt] at sendEq
    have add : ∀ {a b c d : K}, a = b → c = d → a+c = b+d := by intros; subst_vars; rfl
    exact add ord sendEq
  rw [e]
  have v := ReaderSwap.unpack_pack hn (lower hn x).1.val (lower hn x).2
    (lower hn x).1.property
  have snd := congrArg Prod.snd v.symm
  exact Prod.ext (Subtype.ext (congrArg Prod.fst v.symm)) snd

def scaleAt (a : K) (x : RowsAt K h m) : RowsAt K h m := fun i j k => a * x i j k

def inverseOrd (hn : 0 < n) (x : ReaderSwap.Array K s n) : ReaderSwap.OrdIn K s n :=
  firstInv hn (coordinates hn x).1

theorem project_inverse (hn : 0 < n) (x : ReaderSwap.Array K s n) :
    project hn (synthesis (inverseOrd hn x).val) = project hn x :=
  congrArg Subtype.val (first_right hn (coordinates hn x).1)

theorem inverse_unique (hn : 0 < n) (x : ReaderSwap.Array K s n)
    (y : ReaderSwap.OrdIn K s n) (eq : project hn (synthesis y.val) = project hn x) :
    inverseOrd hn x = y := by
  have h : firstDiag hn y = (coordinates hn x).1 := Subtype.ext eq
  rw [inverseOrd,← h,first_left]

theorem inverse_add (hn : 0 < n) (x y : ReaderSwap.Array K s n) :
    (inverseOrd hn (fun i k => x i k + y i k)).val =
      (inverseOrd hn x).val + (inverseOrd hn y).val := by
  let z : ReaderSwap.OrdIn K s n :=
    ⟨(inverseOrd hn x).val + (inverseOrd hn y).val,
      fun i => ((inverseOrd hn x).property i).add ((inverseOrd hn y).property i)⟩
  apply congrArg Subtype.val (inverse_unique hn _ z ?_)
  have e : synthesis z.val = fun i k => synthesis (inverseOrd hn x).val i k +
      synthesis (inverseOrd hn y).val i k := by
    funext i k
    exact congrFun (congrFun (BinarySplit.U_add 1 ((inverseOrd hn x).val i.1)
      ((inverseOrd hn y).val i.1)) i.2) k.val
  rw [e,project_add,project_inverse,project_inverse,project_add]

theorem inverse_scale (hn : 0 < n) (x : ReaderSwap.Array K s n) (a : K) :
    (inverseOrd hn (fun i k => a * x i k)).val = scaleAt a (inverseOrd hn x).val := by
  let z : ReaderSwap.OrdIn K s n :=
    ⟨scaleAt a (inverseOrd hn x).val,by
      intro i j k hk
      rw [scaleAt,(inverseOrd hn x).property i j k hk,Semiring.mul_zero]⟩
  apply congrArg Subtype.val (inverse_unique hn _ z ?_)
  have e : synthesis z.val = fun i k => a*synthesis (inverseOrd hn x).val i k := by
    funext i k
    simp only [synthesis,z,scaleAt,BinarySplit.U,sub_at,shift]
    grind
  rw [e,project_scale,project_inverse,project_scale]

theorem decode_add (hn : 0 < n) (hh : 0 < h) (x y : RowsAt K (n+1) (p s n)) :
    decode hn hh (s:=s) (x+y) = decode hn hh (s:=s) x + decode hn hh (s:=s) y := by
  funext i j k
  exact congrFun (congrFun (congrFun (inverse_add hn
    (gather s (label hh k) x) (gather s (label hh k) y)) i) j) (k/h)

theorem decode_scale (hn : 0 < n) (hh : 0 < h) (x : RowsAt K (n+1) (p s n)) (a : K) :
    decode hn hh (s:=s) (scaleAt a x) = scaleAt a (decode hn hh (s:=s) x) := by
  funext i j k
  exact congrFun (congrFun (congrFun (inverse_scale hn (gather s (label hh k) x) a)
    i) j) (k/h)

end ThinMatmul.PackedBranch.Parallel
