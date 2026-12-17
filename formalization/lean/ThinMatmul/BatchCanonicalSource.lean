import ThinMatmul.MultiRules
import ThinMatmul.BatchCanonical

/-!
# Selecting complete groups from the input

The old copy leg allocates the scheduled evaluation points and label
triples. Each reader converts its own reserved dot digits and residual
dot index to a single index. Their combined index agrees exactly when
the residual indices and all the reserved digits agree.
-/

namespace ThinMatmul.BatchCanonical
open Lean.Grind ThinMatmul.MultiTensor ThinMatmul.PackedDigit
open ThinMatmul.BatchRestriction ThinMatmul.Interpolate ThinMatmul.DisjointRecovery
open ThinMatmul.Panel (indices indices_cover indices_nodup indices_size)
universe u
variable {K : Type u} [Field K] {s I V d m n p a b r : Nat}

def pack {J : Type} [DecidableEq J] (l : List J) (fit : l.length ≤ I)
    (pos : 0 < I) (x : J) : Fin I :=
  if h : x ∈ l then ⟨l.idxOf x,Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem h) fit⟩
  else ⟨0,pos⟩

theorem pack_eq {J : Type} [DecidableEq J] (l : List J) (fit : l.length ≤ I)
    (x y : J) (px py : 0 < I) (hx : x ∈ l) (hy : y ∈ l) :
    pack l fit px x = pack l fit py y ↔ x = y := by
  constructor
  · intro eq
    have h := congrArg Fin.val eq
    simp [pack,hx,hy] at h
    have i := List.idxOf_lt_length_of_mem hx
    have j := List.idxOf_lt_length_of_mem hy
    exact (List.getElem_idxOf i).symm.trans
      ((show l[l.idxOf x] = l[l.idxOf y] by simp [h]).trans (List.getElem_idxOf j))
  · intro h; subst y; rfl

theorem copy_room (I d m n : Nat) : (groups I d m n).length ≤ I := by
  rw [groups,cross_length,List.length_finRange,evaluations_size]
  exact Nat.div_mul_le_self ..

def copyIndex (g : Group I d m n) : Fin I :=
  pack (groups I d m n) (copy_room ..) (Nat.lt_of_lt_of_le g.1.pos (Nat.div_le_self ..)) g

theorem copy_eq (g h : Group I d m n) (hg : g ∈ groups I d m n) (hh : h ∈ groups I d m n) :
    copyIndex g = copyIndex h ↔ g = h := pack_eq _ _ g h _ _ hg hh

def digitDots (V p s : Nat) :=
  cross (List.finRange (dotCount V p s)) (indices (Schedule.fin (p+1)) s)

theorem dot_room (V p s : Nat) : (digitDots V p s).length ≤ V := by
  rw [digitDots,cross_length,List.length_finRange,indices_size,Schedule.size_fin]
  exact Nat.div_mul_le_self ..

def dotIndex (j : Fin (dotCount V p s)) (u : Digits s (p+1)) : Fin V :=
  pack (digitDots V p s) (dot_room ..) (Nat.lt_of_lt_of_le j.pos (Nat.div_le_self ..)) (j,u)

theorem dot_eq (i j : Fin (dotCount V p s)) (u v : Digits s (p+1)) :
    dotIndex i u = dotIndex j v ↔ i = j ∧ u = v :=
  (pack_eq (digitDots V p s) (dot_room ..) (i,u) (j,v) _ _
    (mem_pair (List.mem_finRange _) (indices_cover ..))
    (mem_pair (List.mem_finRange _) (indices_cover ..))).trans (by simp)

def heldRead (x : RawX s a I d m n) : Held I s :=
  (copyIndex x.1, fun i => (x.2 i).val)

def readerRead (y : RawY s p b I V d m n) : Reader I V s :=
  (copyIndex y.1,dotIndex y.2.1 (fun i => (y.2.2 i).1),fun i => (y.2.2 i).2.val)

theorem held_member (x : RawX s a I d m n) :
    heldRead x ∈ cross (List.finRange I) (axes s (fun _ => a+1)) :=
  mem_pair (List.mem_finRange _) ((axes_mem _ _).mpr fun i => (x.2 i).isLt)

theorem reader_member (y : RawY s p b I V d m n) :
    readerRead y ∈ cross (List.finRange I) (cross (List.finRange V) (axes s (fun _ => b))) :=
  mem_pair (List.mem_finRange _)
    (mem_pair (List.mem_finRange _) ((axes_mem _ _).mpr fun i => (y.2.2 i).2.isLt))

theorem base_eq {K : Type u} [CommRing K] (t : Digits s (a+1)) (X : Word s (Cell p b)) (Y : Word s (Cell p (b+a))) :
    base (K := K) t X Y =
      if (fun i => (X i).1) = (fun i => (Y i).1) then
        convolution (fun _ => false) (fun i => (t i).val)
          (fun i => (X i).2.val) (fun i => (Y i).2.val)
      else 0 := by
  let f := fun i => if (X i).1 = (Y i).1 then (1 : K) else 0
  let g := fun i => if (t i).val + (X i).2.val = (Y i).2.val then (1 : K) else 0
  refine Eq.trans (b := prod f * prod g) ?_ ?_
  · rw [prod_mul]
    apply congrArg prod
    funext i
    simp only [coefficient,shifted,Prod.ext_iff,Fin.ext_iff,f,g]
    split <;> split <;> split <;> grind
  · have h : prod f =
        if (fun i => (X i).1) = (fun i => (Y i).1) then 1 else 0 := prod_delta _ _
    rw [h]
    split <;> simp [prod,convolution,g,Semiring.one_mul,Semiring.zero_mul]

theorem source_eq (x : RawX s a I d m n)
    (y : RawY s p (b+r) I V d m n) (z : RawY s p (b+r+a) I V d m n)
    (hx : x.1 ∈ groups I d m n) (hy : y.1 ∈ groups I d m n) (hz : z.1 ∈ groups I d m n) :
    (roots K I V s a b r).coeff (heldRead x) (readerRead y) (readerRead z) =
      (original K s p a b r I V d m n).coeff x y z := by
  simp only [roots,state,heldRead,readerRead,original,copy_eq _ _ hx hy,
    copy_eq _ _ hy hz,dot_eq,base_eq]
  split <;> split <;> (try split) <;> grind

noncomputable def source (K : Type u) [Field K] (I V s p a b r d m n : Nat) :
    Restriction (roots K I V s a b r) (original K s p a b r I V d m n) := by
  let A := roots K I V s a b r
  let B := original K s p a b r I V d m n
  letI : DecidableEq A.X := Classical.typeDecidableEq _
  letI : DecidableEq A.Y := Classical.typeDecidableEq _
  letI : DecidableEq A.Z := Classical.typeDecidableEq _
  have da : A.Distinct := state_distinct ..
  let l : B.X → A.X := heldRead (s := s) (a := a) (I := I) (d := d) (m := m) (n := n)
  let u : B.Y → A.Y := readerRead (s := s) (p := p) (b := b+r) (I := I) (V := V) (d := d) (m := m) (n := n)
  let v : B.Z → A.Z := readerRead (s := s) (p := p) (b := b+r+a) (I := I) (V := V) (d := d) (m := m) (n := n)
  refine ⟨route A B l u v,
    route_valid (A := A) (B := B) da l u v (fun i _ => held_member i)
      (fun i _ => reader_member i) (fun i _ => reader_member i) ?_⟩
  intro x hx y hy z hz
  exact source_eq x y z (member hx).1 (member hy).1 (member hz).1

end ThinMatmul.BatchCanonical
