import ThinMatmul.MultiSplit

/-! The batch and the untouched factors form a tensor product.
The same reindexing works before and after the change of copy count. -/
namespace ThinMatmul.MultiState
open Lean.Grind ThinMatmul.MultiTensor ThinMatmul.PackedDigit
open ThinMatmul.BatchRestriction ThinMatmul.BatchCanonical
universe u
variable {K : Type u} [CommRing K] {s l r I U V W : Nat}

theorem product_nd {A B : Tensor K} (ha : A.Distinct) (hb : B.Distinct) :
    (A.prod B).Distinct :=
  ⟨cross_nodup ha.1 hb.1, cross_nodup ha.2.1 hb.2.1, cross_nodup ha.2.2 hb.2.2⟩

theorem held_mem {a : Fin l → Nat} {x : Held I l} :
    x ∈ cross (List.finRange I) (axes l a) ↔ ∀ i, x.2 i < a i :=
  ⟨fun h => (axes_mem _ _).mp (member h).2,
   fun h => mem_pair (List.mem_finRange _) ((axes_mem _ _).mpr h)⟩

theorem reader_mem {a : Fin l → Nat} {x : Reader I V l} :
    x ∈ cross (List.finRange I) (cross (List.finRange V) (axes l a)) ↔
    ∀ i, x.2.2 i < a i :=
  ⟨fun h => held_mem.mp (member h).2,
   fun h => mem_pair (List.mem_finRange _) (held_mem.mpr h)⟩

namespace Split
variable (π : Split s l r)

def config (I U V W : Nat) (a : Block l) (b : Fin r → Shape) : Config s :=
  ⟨I,U,V,W,π.join a.active b⟩

def separateX (x : Coord I U W s) : Held I l × Reader U W r :=
  ((x.1,π.first x.2.2.2),x.2.1,x.2.2.1,π.last x.2.2.2)
def separateY (y : Coord I V U s) : Reader I V l × Held U r :=
  ((y.1,y.2.1,π.first y.2.2.2),y.2.2.1,π.last y.2.2.2)
def separateZ (z : Coord I W V s) : Reader I V l × Held W r :=
  ((z.1,z.2.2.1,π.first z.2.2.2),z.2.1,π.last z.2.2.2)

def combineX (x : Held I l × Reader U W r) : Coord I U W s :=
  (x.1.1,x.2.1,x.2.2.1,π.join x.1.2 x.2.2.2)
def combineY (y : Reader I V l × Held U r) : Coord I V U s :=
  (y.1.1,y.1.2.1,y.2.1,π.join y.1.2.2 y.2.2)
def combineZ (z : Reader I V l × Held W r) : Coord I W V s :=
  (z.1.1,z.2.1,z.1.2.1,π.join z.1.2.2 z.2.2)

end Split

def separated (K : Type u) [CommRing K] (I U V W : Nat) (a : Block l) (b : Fin r → Shape) :=
  (state K I V l a.x a.y a.z a.flip).prod (remaining K U W b)

theorem separated_nd (I U V W : Nat) (a : Block l) (b : Fin r → Shape) :
    (separated K I U V W a b).Distinct :=
  product_nd (state_distinct ..) (remaining_nd ..)

theorem coefficient_rule (A B C D : Prop) [Decidable A] [Decidable B] [Decidable C]
    [Decidable D] :
    ((if A then (if B then (1:K) else 0) else 0) * (if C ∧ D then 1 else 0)) =
      (if A ∧ C ∧ B ∧ D then 1 else 0) := by
  by_cases h : A <;> by_cases i : B <;> simp [h,i,Semiring.zero_mul,Semiring.one_mul]

namespace Split
variable (π : Split s l r) (a : Block l) (b : Fin r → Shape)

theorem same (x : Coord I U W s) (y : Coord I V U s) (z : Coord I W V s) :
    (separated K I U V W a b).coeff (π.separateX x) (π.separateY y) (π.separateZ z) =
    ((π.config I U V W a b).tensor K).coeff x y z := by
  simp only [separated,Tensor.prod,state,remaining,separateX,separateY,separateZ,
    Block.matching,coefficient_rule,Config.tensor,Config.good,config,π.check]

theorem memX {x : Coord I U W s} :
    π.separateX x ∈ (separated K I U V W a b).xs ↔
      x ∈ ((π.config I U V W a b).tensor K).xs := by
  apply Iff.trans _ scheduled.symm
  exact (show π.separateX x ∈ (separated K I U V W a b).xs ↔
      (∀ i, π.first x.2.2.2 i < a.x i) ∧ (∀ i, π.last x.2.2.2 i < (b i).x) from
    ⟨fun h => ⟨held_mem.mp (member h).1,reader_mem.mp (member h).2⟩,
     fun h => mem_pair (held_mem.mpr h.1) (reader_mem.mpr h.2)⟩).trans
       (π.bounds a.active b Shape.x x.2.2.2).symm

theorem memY {y : Coord I V U s} :
    π.separateY y ∈ (separated K I U V W a b).ys ↔
      y ∈ ((π.config I U V W a b).tensor K).ys := by
  apply Iff.trans _ scheduled.symm
  exact (show π.separateY y ∈ (separated K I U V W a b).ys ↔
      (∀ i, π.first y.2.2.2 i < a.y i) ∧ (∀ i, π.last y.2.2.2 i < (b i).y) from
    ⟨fun h => ⟨reader_mem.mp (member h).1,held_mem.mp (member h).2⟩,
     fun h => mem_pair (reader_mem.mpr h.1) (held_mem.mpr h.2)⟩).trans
       (π.bounds a.active b Shape.y y.2.2.2).symm

theorem memZ {z : Coord I W V s} :
    π.separateZ z ∈ (separated K I U V W a b).zs ↔
      z ∈ ((π.config I U V W a b).tensor K).zs := by
  apply Iff.trans _ scheduled.symm
  exact (show π.separateZ z ∈ (separated K I U V W a b).zs ↔
      (∀ i, π.first z.2.2.2 i < a.z i) ∧ (∀ i, π.last z.2.2.2 i < (b i).z) from
    ⟨fun h => ⟨reader_mem.mp (member h).1,held_mem.mp (member h).2⟩,
     fun h => mem_pair (reader_mem.mpr h.1) (held_mem.mpr h.2)⟩).trans
       (π.bounds a.active b Shape.z z.2.2.2).symm

end Split
end ThinMatmul.MultiState
