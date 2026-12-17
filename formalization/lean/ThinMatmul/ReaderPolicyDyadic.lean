import ThinMatmul.ReaderPolicyStop
import ThinMatmul.WindowMultiProof

/-!
# One reserved digit for each of the two moves at a visit

The dyadic lists used for the arithmetic proofs count from the
shortest lengths. Traverse each band in reverse so that the length
decreases, retaining first-then-second order inside each visit.
`bands` is already in the desired order of execution.
-/
namespace ThinMatmul.ReaderPolicy
open Lean.Grind BlockVariance BlockVariance.Reader WindowShear
open ReaderResidue (Shape Digits)
universe u
variable {K : Type u} [CommRing K] {N : Nat}
    {l : List (Reader K N)} {a : Reader K N}

namespace Setup

private theorem flat_aux (l : List (Reader K N))
    (entry : ∀ {a} (_ : Cursor a l) (x y : a.D.Labels), a.shape x = a.shape y)
    (q v : Word l) :
    multiplicity (roots l) q = multiplicity (roots l) v := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (a.shape q.1).schedule.size * multiplicity (roots l) q.2 =
      (a.shape v.1).schedule.size * multiplicity (roots l) v.2
    have left := congrArg (fun p : Shape N => p.schedule.size) (entry .here q.1 v.1)
    exact (congrArg (· * multiplicity (roots l) q.2) left).trans
      (congrArg (_ * ·) (ih (fun i => entry (.later a i)) q.2 v.2))

def baseSize (s : Setup l) :=
  multiplicity (roots l) (s.layout.encode (fun _ _ => false))

theorem flat (s : Setup l) (q : Word l) : multiplicity (roots l) q = s.baseSize :=
  flat_aux l s.entry _ _

end Setup

namespace DyadicBlock
open ThinMatmul.Dyadic (band stride visits)

theorem radius (hn : 2 ≤ N) : 2^Dyadic.level N ≤ N := by
  have e := (Dyadic.level_bounds hn).2
  by_cases h : N < 2^Dyadic.level N
  · have m := Nat.pow_le_pow_left h 2
    rw [Nat.pow_two,Nat.mul_succ,Nat.succ_mul] at m
    have two := Nat.mul_le_mul_left N hn
    omega
  · omega

def clock (l : List (Reader K N)) : Layout l where
  time _ k := k.val
  ordered _ _ _ lt := lt

theorem time (i : Cursor a l) (k : Fin a.m) : (clock l).time i k = k.val := rfl

def pair (p : Dyadic.Pair) : List Move := [⟨p.u-2,false⟩,⟨p.u-2,true⟩]

def visitsIn (b t : Nat) := (band (visits t b) (stride t b) (visits t b)).reverse

def perRoot (b : Nat) (bands : List Nat) : List Move :=
  (bands.flatMap (visitsIn b)).flatMap pair

theorem perRoot_size (b : Nat) (bands : List Nat) :
    (perRoot b bands).length = 2*(bands.map (fun t => visits t b)).sum := by
  unfold perRoot
  rw [List.length_flatMap]
  simp only [pair,List.length_cons,List.length_nil,List.map_const',List.sum_replicate_nat,
    List.length_flatMap,visitsIn,List.length_reverse,Dyadic.band_length]
  exact Nat.mul_comm _ _

theorem perRoot_append (b : Nat) (u v : List Nat) :
    perRoot b (u ++ v) = perRoot b u ++ perRoot b v := by
  simp [perRoot]

theorem small (b : Nat) (bands : List Nat) (hr : 2^b ≤ N)
    (m : Move) (hm : m ∈ perRoot b bands) : m.n+1 ≤ 2*N := by
  obtain ⟨p,hp,pm⟩ := List.mem_flatMap.mp hm
  obtain ⟨t,_,h⟩ := List.mem_flatMap.mp hp
  have range := Dyadic.band_range (List.mem_reverse.mp h)
  have lo := Dyadic.visits_pos t b
  have hi : visits t b ≤ N :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _)) hr
  simp only [pair,List.mem_cons,List.not_mem_nil,or_false] at pm
  rcases pm with rfl|rfl <;> simp only [Move.n] <;> omega

def alphabet (b : Nat) (bands : List Nat) (hr : 2^b ≤ N) :
    Digits N (perRoot b bands).length where
  second k := ((perRoot b bands).get k).second
  n k := ((perRoot b bands).get k).n
  pos _ := Nat.succ_pos _
  small k := small b bands hr _ (List.get_mem _ k)

theorem by_index {m : Nat} (D : Digits N m) :
    D.moves = List.ofFn D.move := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [ReaderResidue.Digits.moves,ih,List.ofFn_succ]
    rfl

theorem chronological (b : Nat) (bands : List Nat) (hr : 2^b ≤ N) :
    (alphabet b bands hr).moves = perRoot b bands := by
  rw [by_index]
  exact List.ofFn_getElem (xs := perRoot b bands)

private theorem interleave (n : Nat) (w : List Move) :
    (w ++ w.flatMap (List.replicate n)).Perm (w.flatMap (List.replicate (n+1))) := by
  induction w with
  | nil => exact List.Perm.refl _
  | cons a w ih =>
    rw [List.cons_append,List.flatMap_cons,List.flatMap_cons,List.replicate_succ,
      List.cons_append]
    apply List.Perm.cons
    rw [← List.append_assoc]
    refine ((List.perm_append_comm (l₁ := w) (l₂ := List.replicate n a)).append_right _).trans ?_
    rw [List.append_assoc]
    exact ih.append_left _

theorem transpose (n : Nat) (w : List Move) :
    (List.replicate n w).flatten.Perm (w.flatMap (List.replicate n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons]
    exact (ih.append_left _).trans (interleave n w)

theorem by_batch (d b : Nat) (bands : List Nat) :
    ((perRoot b bands).flatMap (List.replicate (2*d))).Perm (blockMoves d b bands) := by
  have two (p : Dyadic.Pair) :
      (pair p).flatMap (List.replicate (2*d)) = pairMoves d p := by
    simp [pair,pairMoves]
  induction bands with
  | nil => exact List.Perm.refl _
  | cons t bands ih =>
    have h : ((visitsIn b t).flatMap (pairMoves d)).Perm (interval d b t) :=
      (List.reverse_perm _).flatMap_right _
    change ((perRoot b (t::bands)).flatMap (List.replicate (2*d))).Perm
      (interval d b t ++ blockMoves d b bands)
    rw [perRoot,List.flatMap_cons,List.flatMap_append,List.flatMap_append,List.flatMap_assoc]
    simp only [two]
    exact h.append ih

variable (K : Type u) [CommRing K]

def reader (b : Nat) (bands : List Nat) (p : Shape N) (hn : 2 ≤ N) (hr : 2^b ≤ N) :
    Reader K N where
  large := hn
  m := (perRoot b bands).length
  D := alphabet b bands hr
  shape _ := p
  eq := inferInstance
  splits := []

def readers (d b : Nat) (bands : List Nat) (p : Shape N) (hn : 2 ≤ N) (hr : 2^b ≤ N) :
    List (Reader K N) := List.replicate (2*d) (reader K b bands p hn hr)

theorem size (d b : Nat) (bands : List Nat) (p : Shape N) (hn : 2 ≤ N) (hr : 2^b ≤ N) :
    (readers K d b bands p hn hr).length = 2*d := List.length_replicate

theorem few (d b : Nat) (bands : List Nat) (p : Shape N) (hn : 2 ≤ N) (hr : 2^b ≤ N) :
    (readers K d b bands p hn hr).length ≤ 2*d := Nat.le_of_eq (size _ _ _ _ _ _ _)

theorem same (d b : Nat) (bands : List Nat) (p : Shape N) (hn : 2 ≤ N) (hr : 2^b ≤ N) :
    (moves (readers K d b bands p hn hr)).Perm (blockMoves d b bands) := by
  unfold moves readers
  rw [List.flatMap_replicate]
  change (List.replicate (2*d) (alphabet b bands hr).moves).flatten.Perm _
  rw [chronological]
  exact (transpose _ _).trans (by_batch d b bands)

theorem width (d b : Nat) (bands : List Nat) (p : Shape N) (hn : 2 ≤ N) (hr : 2^b ≤ N) :
    (moves (readers K d b bands p hn hr)).length ≤ 4*d*2^b*bands.length :=
  Nat.le_trans (Nat.le_of_eq (same K d b bands p hn hr).length_eq)
    (block_size d b bands)

theorem occurs {l : List (Reader K N)} {a : Reader K N} (i : Cursor a l) : a ∈ l := by
  induction i with
  | here => exact List.mem_cons_self
  | later b i ih => exact List.mem_cons_of_mem _ ih

theorem entry (d b : Nat) (bands : List Nat) (p : Shape N) (hn : 2 ≤ N) (hr : 2^b ≤ N)
    {a : Reader K N} (i : Cursor a (readers K d b bands p hn hr)) (x y : a.D.Labels) :
    a.shape x = a.shape y := by
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp (occurs K i)
  rfl

end DyadicBlock
end ThinMatmul.ReaderPolicy
