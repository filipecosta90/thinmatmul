import AddressChartShuffle

/-! A chronological ribbon consists of a sequence of transpositions of
a stamp-by-root array, followed by the requested local permutations. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
namespace ThinMatmul.LiveChart.Cost
open PackedBranch (Job Dots Shapes Plan)
open LiveCap (Site Marked Stamp)
open LiveCap.Inventory
open BlockVariance (Tuple Move)
open ReaderResidue (Digits)
open Adaptive (cfg)
open Cascade.Compile (Poly)
variable {n d s N I m : ℕ} {V : Dots} {jobs : List Job} {F G : Shapes s}
    {q : Plan s jobs F G} {u : Site n d s jobs V} {z : Adaptive}
    {es : List Stamp} {X Y Z W : Type}


open Cut
attribute [local csimp] grid_eq spool_eq peel_eq combine_eq ribbon_eq
variable {ps : List (Piece u F)} {p : Piece u F}

theorem bundle_length (D : Digits n m) (ps : List (ReaderResidue.Shape n)) :
    (bundle D ps).length = ps.length*D.moves.length := by
  induction ps with
  | nil => simp [bundle]
  | cons p ps ih => rw [bundle,List.length_append,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem piece_length (p : Piece u F) :
    (inside u p.1).length = s*(stamps n p.1).length := by
  rw [← p.2.ordered_local.length_eq,bundle_length,p.2.length,← ordered_digits,
    List.length_map]

theorem strip_length (ps : List (Piece u F)) :
    (strip ps).length = s*(flat ps).length := by
  induction ps with
  | nil => simp [flat,strip]
  | cons p ps ih =>
    rw [strip_cons,List.length_append,piece_length,ih,flat,flat,List.flatMap_cons,
      List.length_append,Nat.mul_add,Nat.add_comm]

theorem word_length (o : Cut.Order u F) :
    u.word.length = s*(stamps n u.chunk).length := by
  have h := strip_length o.seq.reverse
  rwa [list_flat,list_strip] at h

def gridFee (s e : ℕ) := 16*((s+1)*(e+1))

/-- A single pass splits the deck. On each axis of the transposed deck,
'pairTuple' traverses exactly the list on its left. -/
def zigzag (p : Piece u F) : Program ((grid p).trans p.2.localOrder) :=
  let x : Program (grid p) :=
    ⟨serialized p,gridFee s (stamps n p.1).length, by rw [grid_eq]⟩
  x.next (rearrange p.2.ordered_local)

def weaveRow : (ps : List (Piece u F)) → Program (spool ps)
  | [] => ⟨Equiv.refl Unit,1,rfl⟩
  | p::ps =>
    let y := weaveRow ps
    let v := zigzag p
    let x := (splitDeck s (flat ps) (stamps n p.1)).trans
      (((Equiv.prodComm _ _).trans (y.out.prodCongr v.out)).trans
        ((pairTuple _ _).trans (castOrder (strip_cons p ps).symm).e))
    let cost := y.fee+v.fee+4*((stamps n p.1).length+1)+4*((strip ps).length+1)+12
    ⟨x,cost,by unfold x;rw [y.law,v.law,spool,peel_eq,combine_eq]⟩

def letterBound (N : ℕ) := 2*N*N^20

def pieceFee (N : ℕ) :=
  gridFee (2*N) (N^20) + (letterBound N+1)*(16*(letterBound N+1)) + 1 +
  4*(N^20+1) + 4*(letterBound N+1) + 12

theorem letter_le (a : Room u N) {r : ℕ} (hr : r ≤ N^20) :
    s*r ≤ letterBound N := Nat.mul_le_mul a.roots hr

theorem zigzag_le (a : Room u N) (p : Piece u F) (few : (stamps n p.1).length ≤ N^20) :
    (zigzag p).fee ≤ gridFee (2*N) (N^20) + (letterBound N+1)*(16*(letterBound N+1)) + 1 := by
  have l := rearrange_le p.2.ordered_local
  rw [piece_length] at l
  have r := letter_le a few
  have sh := a.roots
  simp only [zigzag,Program.next]
  refine Nat.add_le_add_right (Nat.add_le_add ?_ (l.trans ?_)) _
  · unfold gridFee;gcongr
  · gcongr

theorem woven_le (a : Room u N) (ps : List (Piece u F))
    (few : (flat ps).length ≤ N^20) :
    (weaveRow ps).fee ≤ 1 + ps.length*pieceFee N := by
  induction ps with
  | nil => simp [weaveRow]
  | cons p ps ih =>
    have e : (stamps n p.1).length + (flat ps).length ≤ N^20 := by
      simpa only [flat,List.flatMap_cons,List.length_append] using few
    have tail := ih (by omega)
    have one := zigzag_le a p (by omega)
    have more : (strip ps).length ≤ letterBound N := by
      rw [strip_length];exact letter_le a (by omega)
    rw [weaveRow,List.length_cons,Nat.succ_mul ps.length]
    dsimp only
    unfold pieceFee at *
    omega

def arrange (o : Cut.Order u F) : Program (ribbon o) :=
  let v := weaveRow o.seq.reverse
  ⟨((Equiv.cast (congrArg (Deck s) (list_flat o).symm)).trans v.out).trans
    (castOrder (list_strip o)).e,v.fee+4,by rw [v.law];rfl⟩

theorem arrange_le (a : Room u N) (o : Cut.Order u F) :
    (arrange o).fee ≤ 1 + 2*N*pieceFee N + 4 := by
  have l : o.seq.reverse.length ≤ 2*N := by
    rw [List.length_reverse,← List.length_map Sigma.fst,o.cover]
    exact a.banks
  have fee := woven_le a o.seq.reverse (by rw [list_flat];exact a.digits.1)
  exact Nat.add_le_add_right (fee.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ l) _)) _

end ThinMatmul.LiveChart.Cost
