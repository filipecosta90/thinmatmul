import ThinMatmul.PackedBranchLift

/-!
# Inverse-transpose output on the second move

The two child coordinates recovered by the inverse triangular map
are the ordinary decoder and the full middle quotient. Evaluating a
child functional on them is the inverse transpose on that residue.
-/
namespace ThinMatmul.PackedBranch.Parallel
open Lean.Grind ThinMatmul.PolynomialSplit ThinMatmul.ReaderResidue
open ThinMatmul.ReaderSwap (p a1 row synthesis firstInv project first_left firstDiag
  atPivot lowerInv quotient quotient_row inverseTranspose)
universe u
variable {K : Type u} [CommRing K] {h n : Nat} {s : Bool}

def gather (s : Bool) (r : Fin h) (x : RowsAt K (n+1) (p s n)) : ReaderSwap.Array K s n :=
  fun i k => x i.1 i.2 (pos r k.val)

theorem gather_row (r : Fin h) {x : RowsAt K (n+1) (p s n)} (hx : Bound (n*h+h) x)
    (i : Fin (n+1)) : row (gather s r x) i = samples r (x i) := by
  funext j k
  simp only [row,gather,samples,sample]
  split
  · rfl
  · exact (hx i j _ (by rw [← Nat.succ_mul]; exact (pos_ge ..).mpr (by omega))).symm

def coordinates (hn : 0 < n) (x : ReaderSwap.Array K s n) : ReaderSwap.Parent K s hn :=
  (⟨project hn x,ReaderSwap.projected hn x⟩,atPivot hn x)

theorem pack_coordinates (hn : 0 < n) (x : ReaderSwap.Array K s n) :
    ReaderSwap.pack (coordinates hn x).1.val (coordinates hn x).2 = x := by
  funext z k
  change x z k - _ + _ = _
  exact AddCommGroup.sub_add_cancel

def decode (hn : 0 < n) (hh : 0 < h) (x : RowsAt K (n+1) (p s n)) :
    RowsAt K (n+1) (p s n+1) :=
  weave hh (fun r => (lowerInv hn (coordinates hn (gather s r x))).1.val)

theorem decode_left (hn : 0 < n) (hh : 0 < h) (f : RowsAt K (n+1) (p s n+1))
    (hf : Bound (n*h) f) : decode hn hh (s:=s) (ordinary h f) = f := by
  funext i j
  apply samples_ext hh
  intro r
  let y : ReaderSwap.OrdIn K s n :=
    ⟨fun i => samples r (f i),fun i j => sample_short r (hf i j)⟩
  have eq : gather s r (ordinary h f) = synthesis y.val := by
    funext z k
    exact congrFun (congrFun (samples_U r (f z.1)) z.2) k.val
  have e := unweave hh (fun r => (lowerInv hn (coordinates hn
    (gather s r (ordinary h f)))).1.val) r i
  refine (congrFun e j).trans ?_
  rw [eq]
  exact congrFun (congrFun (congrArg Subtype.val (first_left hn y)) i) j

def directionDecoder (K : Type u) [CommRing K] (s : Bool) (hn : 0 < n) (hh : 0 < h) :
    Decoder K (n+1) (p s n) h (n*h) where
  get := decode hn hh (s:=s)
  readback := decode_left hn hh

theorem read_gather (hn : 0 < n) (x : RowsAt K (n+1) (p s n))
    (hx : Bound (n*h+h) x) (r : Fin h) :
    quotient (gather s r x) = request s (exchange h (n*h) (a1 s n*h) x) r := by
  funext z
  simp only [request,exchange,read_residue,Fin.rev_rev]
  rw [quotient_row,gather_row r hx,read_segment (Nat.lt_trans hn (ReaderSwap.apart hn)),
    Fin.rev_rev]

theorem transpose_evaluation (hn : 0 < n) (hh : 0 < h)
    (x : RowsAt K (n+1) (p s n)) (hx : Bound (n*h+h) x)
    (r : Fin h) (y : ReaderSwap.Child K s n → K) :
    inverseTranspose hn y (coordinates hn (gather s r x)) =
      y (⟨fun i => samples r (decode hn hh (s:=s) x i),by
           intro i
           dsimp only [decode]
           rw [unweave]
           exact (lowerInv hn (coordinates hn (gather s r x))).1.property i⟩,
         request s (exchange h (n*h) (a1 s n*h) x) r) := by
  apply congrArg y
  refine Prod.ext (Subtype.ext (funext fun i => (unweave hh (fun t => (lowerInv hn (coordinates hn (gather s t x))).1.val) r i).symm)) ?_
  change quotient (ReaderSwap.pack _ _) = _
  rw [pack_coordinates,read_gather hn x hx]

end ThinMatmul.PackedBranch.Parallel
