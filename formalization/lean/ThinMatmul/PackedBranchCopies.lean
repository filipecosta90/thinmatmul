import ThinMatmul.PackedBranchGroup

/-!
# Taking all evaluation and test copies at group entry

The auxiliary rank can have any finite, nonrepeating wire schedule.
Index each surviving copy by its quotient coordinate and a wire.
All three maps perform the same selection independently.
-/
namespace ThinMatmul.PackedBranch
open Lean.Grind ThinMatmul.MultiTensor ThinMatmul.MultiState
open ThinMatmul.BatchCanonical (pack pack_eq)
open ThinMatmul.PackedDigit (cross cross_length)
universe u
variable {K : Type u} [CommRing K] {J : Type} [DecidableEq J] {I s u v : Nat}
  {V : Dots} {F : Shapes s}

omit [DecidableEq J] in
theorem alloc_size (I : Nat) (l : List J) :
    (cross (List.finRange (I/l.length)) l).length ≤ I := by
  rw [cross_length,List.length_finRange]
  exact Nat.div_mul_le_self _ _

def label (I : Nat) (l : List J) (i : Fin (I/l.length)) (j : J) : Fin I :=
  pack _ (alloc_size I l) (Nat.lt_of_lt_of_le i.pos (Nat.div_le_self ..)) (i,j)

theorem label_eq (I : Nat) (l : List J) (i k : Fin (I/l.length)) (j m : J)
    (hj : j ∈ l) (hm : m ∈ l) : label I l i j = label I l k m ↔ i = k ∧ j = m :=
  (pack_eq _ (alloc_size I l) (i,j) (k,m) _ _
    (mem_pair (List.mem_finRange _) hj) (mem_pair (List.mem_finRange _) hm)).trans
    Prod.ext_iff

def allocate (I : Nat) (l : List J) (x : Coord (I/l.length) u v s × J) : Coord I u v s :=
  (label I l x.1.1 x.2,x.1.2)

theorem allocate_mem (I : Nat) (l : List J) (a : Fin s → Nat)
    (x : Coord (I/l.length) u v s × J) (hx : x ∈ cross (schedule _ _ _ a) l) :
    allocate I l x ∈ schedule I u v a :=
  scheduled.mpr ((scheduled (x:=x.1)).mp (member hx).1)

theorem allocate_eq (I : Nat) (l : List J)
    (x : (config (I/l.length) V F).X × J)
    (y : (config (I/l.length) V F).Y × J)
    (z : (config (I/l.length) V F).Z × J)
    (hx : x.2 ∈ l) (hy : y.2 ∈ l) (hz : z.2 ∈ l) :
    ((config I V F).tensor K).coeff (allocate I l x) (allocate I l y) (allocate I l z) =
      (((config (I/l.length) V F).tensor K).prod (diag K l)).coeff x y z := by
  simp only [Config.tensor,Config.good,config,allocate,label_eq I l _ _ _ _ hx hy,
    label_eq I l _ _ _ _ hy hz,Tensor.prod,diag,delta]
  split <;> split <;> split <;> split <;> grind

noncomputable section
open scoped Classical

def reserveCopies (K : Type u) [CommRing K] (I : Nat) (V : Dots) (F : Shapes s) (l : List J) :
    Restriction ((config I V F).tensor K)
      (((config (I/l.length) V F).tensor K).prod (diag K l)) := by
  refine ⟨_,route_valid (B:=((config (I/l.length) V F).tensor K).prod (diag K l))
    (Config.distinct (config I V F)) (allocate I l) (allocate I l) (allocate I l)
    (allocate_mem I l _) (allocate_mem I l _) (allocate_mem I l _) ?_⟩
  exact fun x hx y hy z hz => allocate_eq I l x y z (member hx).2 (member hy).2 (member hz).2

end
end ThinMatmul.PackedBranch
