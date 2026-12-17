import ThinMatmul.MultiMove

/-! The mirror uses exactly the same integer job, including each floor.
The two side dots therefore have equal size after each pair of batches. -/
namespace ThinMatmul.MultiState
open ThinMatmul.Population
universe u
variable {K : Type u} {n k L i j : Nat}

structure Dots where
  copies : Nat
  side : Nat
  width : Nat

def Dots.dims (d : Dots) : Dims := ⟨d.copies,d.side,d.width,d.side⟩

def Dots.doPair (d : Dots) (J : Job) (n k : Nat) : Dots :=
  ⟨J.copies n k (J.copies n k d.copies),
    if J.reads then J.dots n k d.side else d.side,
    if J.reads then d.width else J.dots n k (J.dots n k d.width)⟩

def mirror (l : List Shape) := l.map Shape.reflect
def both (l : List Shape) := l ++ mirror l
def Paired (K : Type u) (L n k i : Nat) (d e : Dots) (l m : List Shape) :=
  Carries K L n k i d.dims e.dims (both l) (both m)

namespace Paired
variable {d e f : Dots} {l m z l' m' : List Shape}

theorem trans (h : Paired K L n k i d e l m) (g : Paired K L n k j e f m z) :
    Paired K L n k (i+j) d f l z := Carries.trans h g

theorem perm_both (p : l.Perm m) : (both l).Perm (both m) :=
  p.append (p.map _)

theorem reorder (h : Paired K L n k i d e l m) (p : l'.Perm l) (q : m'.Perm m) :
    Paired K L n k i d e l' m' := Carries.reorder h (perm_both p) (perm_both q)

theorem more (h : Paired K L n k i d e l m) (z : List Shape) :
    Paired K L n k i d e (l ++ z) (m ++ z) := by
  have aux (a : List Shape) : (both (a ++ z)).Perm (both a ++ both z) := by
    apply List.perm_iff_count.mpr
    intro x
    simp only [both,mirror,List.map_append,List.count_append]
    omega
  exact (Carries.more h (both z)).reorder (aux _) (aux _)

theorem swap (h : Paired K L n k i d e l m) : Paired K L n k i d e (mirror l) (mirror m) := by
  have aux (a : List Shape) : (both (mirror a)).Perm (both a) := by
    have he : Shape.reflect ∘ Shape.reflect = id := by
      funext x
      rcases x with ⟨_,_,_,i⟩
      cases i <;> rfl
    simp only [both,mirror,List.map_map,he,List.map_id]
    exact List.perm_append_comm
  exact Carries.reorder h (aux _) (aux _)

/-- Arbitrary initial dimensions allow the second batch to use
the copy count left over from the first. -/
theorem pair (p : Carries K L n k i d.dims f.dims l m) (q : Carries K L n k j f.dims e.dims l m) :
    Paired K L n k (i+j) d e l m := by
  exact (p.more (mirror l)).trans
    ((q.reflect.more m).reorder List.perm_append_comm List.perm_append_comm)

end Paired

/-- Sizes are stored minus one. The length on the output leg is
determined by the two other lengths. -/
def rootX (y z : Nat) : Shape := ⟨y+z+1,y+1,z+1,.x⟩
def rootY (x z : Nat) : Shape := ⟨x+1,x+z+1,z+1,.y⟩
def rootZ (x y : Nat) : Shape := ⟨x+1,y+1,x+y+1,.z⟩

def swaps (J : Job) := (counts J.move J.early J.size).exchange

def before (J : Job) (x y : Nat) := List.replicate J.size (rootZ x (y+J.move.h))
def after (J : Job) (x y z : Nat) := List.replicate (J.size - swaps J) (rootZ x y) ++
  List.replicate (swaps J) (rootY x z)

theorem parent_eq (J : Job) (x y : Nat) :
    List.ofFn (parent J.size x (y+1) J.move.h).active = before J x y := by
  have h : (parent J.size x (y+1) J.move.h).active = fun _ => rootZ x (y+J.move.h) := by
    funext i
    simp only [parent,Block.active,rootZ,Bool.false_eq_true,ite_false]
    congr 1 <;> omega
  rw [h,← list_of_range]
  simp [List.map_const',before]

theorem combine_replicates {D : Type} (a b : Nat) (x : D) :
    List.replicate (a+b) x = List.replicate a x ++ List.replicate b x := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_add,List.replicate_succ,ih,List.replicate_succ (n := a),List.cons_append]

theorem child_eq (J : Job) (x y z : Nat) (ok : J.move.Valid) :
    List.ofFn (child x (y+1) (z+1) J.word).active = after J x y z := by
  let g := fun j : Fin 4 => if j = 3 then rootY x z else rootZ x y
  have he : (child x (y+1) (z+1) J.word).active = g ∘ J.word := by
    funext i
    by_cases h : J.word i = 3 <;>
      simp [child,Block.active,g,rootY,rootZ,Interpolate.sourceLength,Interpolate.targetLength,h] <;>
      omega
  let c := counts J.move J.early J.size
  have fit : c.Fits J.size := count_fits ok _ _
  let a := List.replicate (c.first J.size) (0:Fin 4) ++ List.replicate c.middle 1 ++
      List.replicate c.middle 2 ++ List.replicate c.exchange 3
  have len : a.length = J.size := by simpa [a,Nat.add_assoc] using counts_sum fit
  have e : List.ofFn J.word = a := by
    apply List.ext_getElem (by simp [len])
    intro i hi hj
    rw [List.getElem_ofFn]
    change a[i]?.getD 0 = _
    rw [List.getElem?_eq_getElem hj]
    rfl
  rw [he,← List.map_ofFn,e]
  have j : c.first J.size + c.middle + c.middle = J.size - c.exchange := by
    have := counts_sum fit
    omega
  simp only [a,List.map_append,List.map_replicate]
  rw [show g 0 = rootZ x y by rfl, show g 1 = rootZ x y by rfl, show g 2 = rootZ x y by rfl,
    show g 3 = rootY x z by rfl,← combine_replicates,← combine_replicates,j]
  rfl

end ThinMatmul.MultiState
