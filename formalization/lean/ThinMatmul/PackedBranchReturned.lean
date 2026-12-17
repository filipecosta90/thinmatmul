import ThinMatmul.PackedBranchCopies
import ThinMatmul.PackedRestriction

/-!
# Combining the returned dots and history copies

Each returned column word enlarges the dot on the pair of legs
that read it. Both readers enumerate that word in the same order.
Independently, each history adds a copy of the remaining tensor.
-/
namespace ThinMatmul.PackedBranch
open Lean.Grind ThinMatmul.MultiTensor ThinMatmul.MultiState
open ThinMatmul.PackedHistory (Batch History all)
open ThinMatmul.PackedRestriction (Dimensions Dot Row box returning dots legs ys ws)
open ThinMatmul.PackedDigit (cross cross_length)
universe u
variable {K : Type u} [CommRing K] {J : Type} {s I a b d : Nat} {V : Dots} {F : Shapes s}

def choose (l : List J) (i : Fin (a*l.length)) : Fin a × J :=
  Panel.pick (cross (List.finRange a) l) (by rw [cross_length,List.length_finRange]; exact Nat.le_refl _) i

theorem choose_eq (l : List J) (nd : l.Nodup) (i j : Fin (a*l.length)) :
    choose l i = choose l j ↔ i = j := by
  unfold choose Panel.pick
  rw [(PackedDigit.cross_nodup (List.nodup_finRange _) nd).getElem_inj,Fin.ext_iff]

theorem choose_mem (l : List J) (i : Fin (a*l.length)) : (choose l i).2 ∈ l :=
  (member (show choose l i ∈ cross (List.finRange _) l from List.getElem_mem _)).2

def volume (d : Nat) (L : Dimensions) : Dots := fun i => (box (L i) d).length

theorem volume_eq (d : Nat) (L : Dimensions) (i : Fin 3) :
    volume d L i = ((List.range d).map (L i)).prod :=
  PackedRestriction.box_length _ _

def unpack (l : List Batch) (u v : List Row)
    (x : Coord (I*(all l).length) (a*u.length) (b*v.length) s) :
    History l × Coord I a b s × Dot :=
  let c := choose (all l) x.1
  let p := choose u x.2.1
  let q := choose v x.2.2.1
  (c.2,(c.1,p.1,q.1,x.2.2.2),p.2,q.2)

theorem unpack_mem (l : List Batch) (u v : List Row) (f : Fin s → Nat)
    (x : Coord (I*(all l).length) (a*u.length) (b*v.length) s)
    (hx : x ∈ schedule _ _ _ f) :
    unpack l u v x ∈ cross (all l) (cross (schedule I a b f) (cross u v)) :=
  mem_pair (choose_mem _ _) (mem_pair (scheduled.mpr ((scheduled (x:=x)).mp hx))
    (mem_pair (choose_mem _ _) (choose_mem _ _)))

theorem adjacent (x y z : Dot) :
    ys (legs x y z) = ws (legs x y z) ↔ x.1 = y.2 ∧ y.1 = z.2 ∧ z.1 = x.2 := by
  constructor
  · intro h
    exact ⟨congrFun h 2,congrFun h 0,congrFun h 1⟩
  · rintro ⟨a,b,c⟩
    funext i
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl|rfl|rfl
    · exact b
    · exact c
    · exact a

def aligned (l : List Batch) (I : Nat) (V : Dots) (F : Shapes s)
    (x : History l × (config I V F).X × Dot)
    (y : History l × (config I V F).Y × Dot)
    (z : History l × (config I V F).Z × Dot) : Prop :=
  (x.1 = y.1 ∧ x.1 = z.1) ∧ (config I V F).good x.2.1 y.2.1 z.2.1 ∧
    ys (legs x.2.2 y.2.2 z.2.2) = ws (legs x.2.2 y.2.2 z.2.2)

noncomputable section
open scoped Classical

def returnedTensor (K : Type u) [CommRing K] (l : List Batch) (I : Nat) (V : Dots) (F : Shapes s)
    (d : Nat) (L : Dimensions) :=
  (diag K (all l)).prod (((config I V F).tensor K).prod (dots K d L))

theorem matches_coeff (l : List Batch) (I : Nat) (V : Dots) (F : Shapes s)
    (d : Nat) (L : Dimensions)
    (x : History l × (config I V F).X × Dot)
    (y : History l × (config I V F).Y × Dot)
    (z : History l × (config I V F).Z × Dot) :
    (returnedTensor K l I V F d L).coeff x y z =
      if aligned l I V F x y z then 1 else 0 := by
  simp only [returnedTensor,Tensor.prod,diag,delta,Config.tensor,dots,aligned]
  split <;> split <;> split <;> split <;> simp_all [Semiring.mul_zero,Semiring.zero_mul,
    Semiring.one_mul]

theorem matches_eq (l : List Batch) (I : Nat) (V : Dots) (F : Shapes s)
    (d : Nat) (L : Dimensions)
    (x : (config (I*(all l).length) (times V (volume d L)) F).X)
    (y : (config (I*(all l).length) (times V (volume d L)) F).Y)
    (z : (config (I*(all l).length) (times V (volume d L)) F).Z) :
    aligned l I V F
      (unpack l (box (L 2) d) (box (L 1) d) x)
      (unpack l (box (L 0) d) (box (L 2) d) y)
      (unpack l (box (L 1) d) (box (L 0) d) z) ↔
    (config (I*(all l).length) (times V (volume d L)) F).good x y z := by
  have xy := choose_eq (all l) (PackedHistory.all_nd _) (a:=I) x.1 y.1
  have yz := choose_eq (all l) (PackedHistory.all_nd _) (a:=I) y.1 z.1
  have a := choose_eq (box (L 2) d) (PackedRestriction.box_nd ..) (a:=V 2) x.2.1 y.2.2.1
  have b := choose_eq (box (L 0) d) (PackedRestriction.box_nd ..) (a:=V 0) y.2.1 z.2.2.1
  have c := choose_eq (box (L 1) d) (PackedRestriction.box_nd ..) (a:=V 1) z.2.1 x.2.2.1
  rw [Prod.ext_iff] at xy yz a b c
  simp only [aligned,unpack,adjacent,Config.good,config]
  constructor
  · rintro ⟨⟨i,j⟩,⟨⟨u,v,t⟩,⟨p,q⟩,rest⟩,e,f,g⟩
    exact ⟨⟨xy.mp ⟨u,i⟩,yz.mp ⟨v,i.symm.trans j⟩,b.mp ⟨t,f⟩⟩,⟨a.mp ⟨p,e⟩,c.mp ⟨q,g⟩⟩,rest⟩
  · rintro ⟨⟨u,v,t⟩,⟨p,q⟩,rest⟩
    obtain ⟨u,i⟩ := xy.mpr u
    obtain ⟨v,j⟩ := yz.mpr v
    exact ⟨⟨i,i.trans j⟩,⟨⟨u,v,(b.mpr t).1⟩,⟨(a.mpr p).1,(c.mpr q).1⟩,rest⟩,
      (a.mpr p).2,(b.mpr t).2,(c.mpr q).2⟩

theorem returned_nd (K : Type u) [CommRing K] (l : List Batch) (I : Nat) (V : Dots)
    (F : Shapes s) (d : Nat) (L : Dimensions) : (returnedTensor K l I V F d L).Distinct :=
  Tensor.Distinct.prod (A:=diag K (all l))
    ⟨PackedHistory.all_nd _,PackedHistory.all_nd _,PackedHistory.all_nd _⟩
    ((Config.distinct (config I V F)).prod (PackedRestriction.dots_nd K d L))

def combine (K : Type u) [CommRing K] (l : List Batch) (I : Nat) (V : Dots)
    (F : Shapes s) (d : Nat) (L : Dimensions) :
    Restriction (returnedTensor K l I V F d L)
      ((config (I*(all l).length) (times V (volume d L)) F).tensor K) := by
  refine ⟨_,route_valid (B:=(config (I*(all l).length) (times V (volume d L)) F).tensor K)
    (returned_nd K l I V F d L)
    (unpack l (box (L 2) d) (box (L 1) d)) (unpack l (box (L 0) d) (box (L 2) d))
    (unpack l (box (L 1) d) (box (L 0) d))
    (unpack_mem l _ _ _) (unpack_mem l _ _ _) (unpack_mem l _ _ _) ?_⟩
  intro x _ y _ z _
  refine (matches_coeff l I V F d L _ _ _).trans ?_
  refine (@ite_cond_congr K _ _ ?_ ?_ 1 0 (propext (matches_eq l I V F d L x y z)))

end
end ThinMatmul.PackedBranch
