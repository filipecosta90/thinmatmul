import ThinMatmul.ReaderPolicyDyadic

/-!
# Two candidate outputs for a single list of roots

On a move decreasing leg j the output can be either of the other
two legs. Reserve one digit for each possibility. A held batch and
an empty batch occupy their positions but induce no split.

There are still 2d roots. Duplicating the possible positions replaces
d by 2d in the variance bound. Equivalently, it duplicates the list
of bands without changing the variance parameter d.
-/
namespace ThinMatmul.ReaderPolicy.DyadicBlock
open Lean.Grind BlockVariance BlockVariance.Reader
open ReaderResidue (Shape Digits)
universe u
variable {K : Type u} [CommRing K] {N : Nat}
    {l : List (Reader K N)} {a : Reader K N}

namespace Dual

def perRoot (b : Nat) (bands : List Nat) :=
  (DyadicBlock.perRoot b bands).flatMap (List.replicate 2)

theorem length (b : Nat) (bands : List Nat) :
    (perRoot b bands).length = 2*(DyadicBlock.perRoot b bands).length := by
  rw [perRoot,List.length_flatMap]
  simp only [List.length_replicate,List.map_const',List.sum_replicate_nat,Nat.mul_comm]

theorem append (b : Nat) (u v : List Nat) :
    perRoot b (u ++ v) = perRoot b u ++ perRoot b v := by
  rw [perRoot,perRoot_append,List.flatMap_append]; rfl

def alphabet (b : Nat) (bands : List Nat) (hr : 2^b ≤ N) :
    Digits N (perRoot b bands).length where
  second k := ((perRoot b bands).get k).second
  n k := ((perRoot b bands).get k).n
  pos _ := Nat.succ_pos _
  small k := by
    apply small b bands hr
    have h := List.get_mem (perRoot b bands) k
    unfold perRoot at h
    obtain ⟨m,hm,h⟩ := List.mem_flatMap.mp h
    exact (List.mem_replicate.mp h).2.symm ▸ hm

theorem chronological (b : Nat) (bands : List Nat) (hr : 2^b ≤ N) :
    (alphabet b bands hr).moves = perRoot b bands := by
  rw [by_index]
  exact List.ofFn_getElem (xs := perRoot b bands)

variable (K : Type u) [CommRing K]

def reader (b : Nat) (bands : List Nat) (hn : 2 ≤ N) (hr : 2^b ≤ N) (p : Shape N) :
    Reader K N where
  large := hn
  m := (perRoot b bands).length
  D := alphabet b bands hr
  shape _ := p
  eq := inferInstance
  splits := []

/-- Each root can enter with its own residue and shared sizes. -/
def make (b : Nat) (bands : List Nat) (hn : 2 ≤ N) (hr : 2^b ≤ N)
    (ps : List (Shape N)) : List (Reader K N) :=
  ps.map (reader K b bands hn hr)

theorem make_size (b : Nat) (bands : List Nat) (hn : 2 ≤ N) (hr : 2^b ≤ N)
    (ps : List (Shape N)) : (make K b bands hn hr ps).length = ps.length :=
  List.length_map _

theorem make_entry (b : Nat) (bands : List Nat) (hn : 2 ≤ N) (hr : 2^b ≤ N)
    (ps : List (Shape N)) {a : Reader K N} (i : Cursor a (make K b bands hn hr ps))
    (x y : a.D.Labels) : a.shape x = a.shape y := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp (occurs K i)
  rfl

theorem make_digits (b : Nat) (bands : List Nat) (hn : 2 ≤ N) (hr : 2^b ≤ N)
    (ps : List (Shape N)) {a : Reader K N} (i : Cursor a (make K b bands hn hr ps)) :
    a.m = 2*(DyadicBlock.perRoot b bands).length := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp (occurs K i)
  exact length _ _

theorem make_same (d b : Nat) (bands : List Nat) (hn : 2 ≤ N) (hr : 2^b ≤ N)
    (ps : List (Shape N)) (len : ps.length = 2*d) :
    (moves (make K b bands hn hr ps)).Perm (blockMoves (2*d) b bands) := by
  have eq : moves (make K b bands hn hr ps) =
      (List.replicate (2*d) (perRoot b bands)).flatten := by
    rw [moves,make,List.flatMap_map]
    change (ps.flatMap (fun _ => (alphabet b bands hr).moves)) = _
    rw [List.flatMap_def,List.map_const',len,chronological]
  rw [eq]
  refine (transpose _ _).trans ?_
  rw [perRoot,List.flatMap_assoc]
  simp only [List.flatMap_replicate,List.flatten_replicate_replicate]
  exact by_batch (2*d) b bands

theorem make_same_bands (d b : Nat) (bands : List Nat) (hn : 2 ≤ N) (hr : 2^b ≤ N)
    (ps : List (Shape N)) (len : ps.length = 2*d) :
    (moves (make K b bands hn hr ps)).Perm (blockMoves d b (bands ++ bands)) := by
  refine (make_same K d b bands hn hr ps len).trans ?_
  have both : (blockMoves (2*d) b bands).Perm
      (blockMoves d b bands ++ blockMoves d b bands) := by
    refine (by_batch (2*d) b bands).symm.trans ?_
    have e : (DyadicBlock.perRoot b bands).flatMap (List.replicate (2*(2*d))) =
        (((DyadicBlock.perRoot b bands).flatMap (List.replicate (2*d))).flatMap
          (List.replicate 2)) := by
      rw [List.flatMap_assoc]
      simp only [List.flatMap_replicate,List.flatten_replicate_replicate,Nat.mul_comm 2 (2*d)]
    rw [e]
    refine ((transpose 2 _).symm.trans ?_)
    rw [List.replicate_succ,List.replicate_succ,List.replicate_zero,List.flatten_cons,
      List.flatten_cons,List.flatten_nil,List.append_nil]
    exact (by_batch d b bands).append (by_batch d b bands)
  unfold blockMoves
  rw [List.flatMap_append]
  exact both

def readers (d b : Nat) (bands : List Nat) (p : Shape N) (hn : 2 ≤ N) (hr : 2^b ≤ N) :=
  make K b bands hn hr (List.replicate (2*d) p)

theorem size (d b : Nat) (bands : List Nat) (p : Shape N) (hn : 2 ≤ N) (hr : 2^b ≤ N) :
    (readers K d b bands p hn hr).length = 2*d :=
  (make_size _ _ _ _ _ _).trans List.length_replicate

theorem few (d b : Nat) (bands : List Nat) (p : Shape N) (hn : 2 ≤ N) (hr : 2^b ≤ N) :
    (readers K d b bands p hn hr).length ≤ 2*(2*d) := by
  rw [size]; omega

theorem same (d b : Nat) (bands : List Nat) (p : Shape N) (hn : 2 ≤ N) (hr : 2^b ≤ N) :
    (moves (readers K d b bands p hn hr)).Perm (blockMoves (2*d) b bands) :=
  make_same _ _ _ _ _ _ _ List.length_replicate

theorem width (d b : Nat) (bands : List Nat) (p : Shape N) (hn : 2 ≤ N) (hr : 2^b ≤ N) :
    (moves (readers K d b bands p hn hr)).length ≤ 4*(2*d)*2^b*bands.length :=
  Nat.le_trans (Nat.le_of_eq (same K d b bands p hn hr).length_eq)
    (block_size (2*d) b bands)

theorem entry (d b : Nat) (bands : List Nat) (p : Shape N) (hn : 2 ≤ N) (hr : 2^b ≤ N)
    {a : Reader K N} (i : Cursor a (readers K d b bands p hn hr)) (x y : a.D.Labels) :
    a.shape x = a.shape y :=
  make_entry _ _ _ _ _ _ i x y

end Dual
end ThinMatmul.ReaderPolicy.DyadicBlock
