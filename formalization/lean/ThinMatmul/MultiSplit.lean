import ThinMatmul.MultiState

/-! Reorder the factor positions to isolate the current batch.
Neither their original ordering nor equal lengths on the other factors
are required. -/
namespace ThinMatmul.MultiState
open Lean.Grind ThinMatmul.MultiTensor ThinMatmul.PackedDigit
open ThinMatmul.BatchRestriction ThinMatmul.BatchCanonical ThinMatmul.Panel
universe u
variable {K : Type u} [CommRing K] {s l r : Nat}

structure Split (s l r : Nat) where
  pos : Fin l ⊕ Fin r → Fin s
  read : Fin s → Fin l ⊕ Fin r
  at_pos : ∀ i, read (pos i) = i
  at_read : ∀ i, pos (read i) = i

namespace Split
variable (π : Split s l r) {D : Type}

def join (a : Fin l → D) (b : Fin r → D) (i : Fin s) := Sum.elim a b (π.read i)
def first (x : Fin s → D) (i : Fin l) := x (π.pos (.inl i))
def last (x : Fin s → D) (i : Fin r) := x (π.pos (.inr i))

@[simp] theorem first_join (a : Fin l → D) (b : Fin r → D) :
    π.first (π.join a b) = a := funext fun i => by simp [first,join,π.at_pos]
@[simp] theorem last_join (a : Fin l → D) (b : Fin r → D) :
    π.last (π.join a b) = b := funext fun i => by simp [last,join,π.at_pos]
@[simp] theorem join_back (a : Fin s → D) :
    π.join (π.first a) (π.last a) = a := by
  funext i
  conv => rhs; rw [← π.at_read i]
  unfold join
  cases π.read i <;> rfl

theorem all (f : Fin s → Prop) :
    (∀ i, f i) ↔ (∀ i, f (π.pos (.inl i))) ∧ (∀ i, f (π.pos (.inr i))) := by
  refine ⟨fun h => ⟨fun _ => h _, fun _ => h _⟩, fun h i => ?_⟩
  rw [← π.at_read i]
  cases π.read i with
  | inl i => exact h.1 i
  | inr i => exact h.2 i

theorem bounds (a : Fin l → Shape) (b : Fin r → Shape) (f : Shape → Nat)
    (x : Fin s → Nat) :
    (∀ i, x i < f (π.join a b i)) ↔
    (∀ i, π.first x i < f (a i)) ∧ (∀ i, π.last x i < f (b i)) := by
  rw [π.all]
  simp [first,last,join,π.at_pos]

theorem check (a : Fin l → Shape) (b : Fin r → Shape) (x y z : Fin s → Nat) :
    (∀ i, (π.join a b i).ok (x i) (y i) (z i)) ↔
    (∀ i, (a i).ok (π.first x i) (π.first y i) (π.first z i)) ∧
    (∀ i, (b i).ok (π.last x i) (π.last y i) (π.last z i)) := by
  rw [π.all]
  simp [first,last,join,π.at_pos]
end Split

structure Block (l : Nat) where
  x : Fin l → Nat
  y : Fin l → Nat
  z : Fin l → Nat
  flip : Fin l → Bool

def Block.active (a : Block l) (i : Fin l) : Shape :=
  ⟨a.x i,a.y i,a.z i,if a.flip i then .y else .z⟩

def remaining (K : Type u) [CommRing K] (U W : Nat) (b : Fin r → Shape) : Tensor K where
  X := Reader U W r
  Y := Held U r
  Z := Held W r
  xs := cross (List.finRange U) (cross (List.finRange W) (axes r (Shape.x ∘ b)))
  ys := cross (List.finRange U) (axes r (Shape.y ∘ b))
  zs := cross (List.finRange W) (axes r (Shape.z ∘ b))
  coeff x y z := if (x.1 = y.1 ∧ z.1 = x.2.1) ∧
      ∀ i, (b i).ok (x.2.2 i) (y.2 i) (z.2 i) then 1 else 0

theorem remaining_nd (U W : Nat) (b : Fin r → Shape) : (remaining K U W b).Distinct :=
  ⟨cross_nodup (List.nodup_finRange _) (cross_nodup (List.nodup_finRange _) (axes_nodup _)),
    cross_nodup (List.nodup_finRange _) (axes_nodup _),
    cross_nodup (List.nodup_finRange _) (axes_nodup _)⟩

theorem indicator_prod (P : Fin l → Prop) [DecidablePred P] :
    (List.ofFn (fun i => if P i then (1:K) else 0)).prod = if ∀ i, P i then 1 else 0 := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [List.ofFn_succ,List.prod_cons,ih (fun i => P i.succ)]
    by_cases h : P 0 <;> simp [Fin.forall_fin_succ,h,Semiring.one_mul,Semiring.zero_mul]

theorem Block.matching (a : Block l) (x y z : Fin l → Nat) :
    convolution (K := K) a.flip x y z =
      if ∀ i, (a.active i).ok (x i) (y i) (z i) then 1 else 0 := by
  unfold convolution
  rw [indicator_prod]
  have h : (∀ i, (if a.flip i then x i + z i = y i else x i + y i = z i)) ↔
      ∀ i, (a.active i).ok (x i) (y i) (z i) := by
    apply forall_congr'
    intro i
    cases e : a.flip i <;> simp [Shape.ok,active,e,Nat.add_comm]
  simp only [h]

end ThinMatmul.MultiState
