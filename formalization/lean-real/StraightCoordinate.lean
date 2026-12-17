import StraightMerge
import ThinMatmul.CoordinateBatchHeight

/-! Allocate a dense replacement row on each register write. The previous
addresses persist, even if the destination is an operand. -/
namespace ThinMatmul.BatchBuilder
open Lean.Grind Transpose GroupedRect IntegerGates MultiTensor ScanCircuit
open Copies PowerFormula
open CoordinateBatchHeight (dense)
variable {I J R : Type} {a b : Nat}

def inputs (a : Nat) := (Schedule.fin a).either (Schedule.fin a)

theorem inputs_nd (a : Nat) : (inputs a).entries.Nodup :=
  Dense.distinct_sum _ _ (List.nodup_finRange _) (List.nodup_finRange _)

def slopes (c : Fin a → Int) (i : Fin a) : (Fin a ⊕ Fin a) → Int :=
  Sum.elim (fun j => delta i j) (fun j => delta i j * c i)

def mixer (c : Fin a → Int) : Network Int (Fin a ⊕ Fin a) (Fin a) :=
  Dense.network (inputs a) (Schedule.fin a) (inputs_nd a) (List.nodup_finRange _) (slopes c)

theorem mixer_bound (c : Fin a → Int) (small : ∀ i, (c i).natAbs ≤ 2^b) :
    Bounded (mixer c).gates b ∧ (mixer c).cost ≤ 8*a^2 := by
  unfold mixer
  refine ⟨dense _ _ _ _ _ ?_,?_⟩
  · intro i j
    have h := Nat.two_pow_pos b
    rcases j with j|j
    · simp only [slopes,Sum.elim_inl,delta]
      split <;> first | exact h | exact Nat.zero_le _
    · simp only [slopes,Sum.elim_inr,delta]
      split <;> simp [small]
  · erw [Dense.cost,inputs,Schedule.size_either,Schedule.size_fin]
    rw [Nat.pow_two]
    have h := Nat.le_self_pow (by decide : 2 ≠ 0) a
    rw [Nat.pow_two] at h
    grind

theorem mixer_eval (c : Fin a → Int) (X Y : Fin a → Int) (i : Fin a) :
    (mixer c).eval (Sum.elim X Y) i = X i + c i*Y i := by
  unfold mixer
  erw [Dense.correct,ScanCircuit.dot]
  change sumOn (((List.finRange a).map Sum.inl) ++ (List.finRange a).map Sum.inr) _ = _
  rw [sum_append,sum_map,sum_map]
  congr 1
  · exact pick _ (List.nodup_finRange _) _ (List.mem_finRange _) X
  refine Eq.trans ?_ (pick _ (List.nodup_finRange _) i (List.mem_finRange _) (fun j => c i * Y j))
  apply congr_sum
  intro j _
  exact Int.mul_assoc _ _ _

structure Cells (I R : Type) (a : Nat) where
  O : Type
  N : Network Int I O
  source : I → O
  zero : O
  row : R → Fin a → O

namespace Cells
universe w
variable {A : Type w} [CommRing A] (D : Coordinates Int A a)
  (B : Cells I R a)

def Represents (V : (I → Int) → R → A) :=
  (∀ z, B.N.eval z ∘ B.source = z) ∧ (∀ z, B.N.eval z B.zero = 0) ∧
    ∀ z r i, B.N.eval z (B.row r i) = D.coord i (V z r)

def init [DecidableEq I] (s : Schedule I) (h : s.entries.Nodup) : Cells I R a :=
  ⟨_,start s h,Sum.inl,.inr (),fun _ _ => .inr ()⟩

theorem init_spec [DecidableEq I] (s : Schedule I) (h : s.entries.Nodup) :
    Represents D (init (R:=R) s h) (fun _ _ => 0) :=
  ⟨initial s h,start_zero s h,fun z _ i => (start_zero s h z).trans (CoordinateBatch.zero D i).symm⟩

variable [DecidableEq R]
def record (r : R) (P : Network Int J (Fin a)) (f : J → B.O) : Cells I R a :=
  ⟨_,Bank.graft B.N P f,Sum.inl ∘ B.source,.inl B.zero,
    put (fun u => Sum.inl ∘ B.row u) r Sum.inr⟩

theorem record_spec {V : (I → Int) → R → A} (h : Represents D B V) (r : R)
    (P : Network Int J (Fin a)) (f : J → B.O) (Y : (I → Int) → A)
    (step : ∀ z i, P.eval (B.N.eval z ∘ f) i = D.coord i (Y z)) :
    Represents D (B.record r P f) (fun z => put (V z) r (Y z)) := by
  refine ⟨fun z => funext (fun i => (Bank.old ..).trans (congrFun (h.1 z) i)),
    fun z => (Bank.old ..).trans (h.2.1 z),?_⟩
  intro z j i
  by_cases eq : j = r
  · subst j
    simp only [record,put,ite_true]
    exact (Bank.fresh ..).trans (step z i)
  simp only [record,put,ite_eq_right eq,Function.comp_apply]
  exact (Bank.old ..).trans (h.2.2 z j i)

def combine (r : R) (y : Fin a → B.O) (c : Fin a → Int) : Cells I R a :=
  B.record r (mixer c) (Sum.elim (B.row r) y)

theorem combine_spec {V : (I → Int) → R → A} (h : Represents D B V) (r : R)
    (y : Fin a → B.O) (c : Fin a → Int) (Y : (I → Int) → A)
    (step : ∀ z i, D.coord i (V z r) + c i * B.N.eval z (y i) = D.coord i (Y z)) :
    Represents D (B.combine r y c) (fun z => put (V z) r (Y z)) := by
  apply record_spec D B h
  intro z i
  have e : B.N.eval z ∘ Sum.elim (B.row r) y =
      Sum.elim (fun j => D.coord j (V z r)) (B.N.eval z ∘ y) := by
    funext x
    rcases x with x|x
    · exact h.2.2 z r x
    rfl
  rw [e,mixer_eval]
  exact step z i

theorem combine_cost (ok : Bounded B.N.gates b) (r : R)
    (y : Fin a → B.O) (c : Fin a → Int) (small : ∀ i, (c i).natAbs ≤ 2^b) :
    let E := B.combine r y c
    Bounded E.N.gates b ∧ E.N.cost ≤ B.N.cost + 8*a^2 := by
  obtain ⟨safe,cost⟩ := mixer_bound c small
  exact ⟨MergeBatchHeight.graft _ _ _ ok safe,
    Nat.le_trans (Nat.le_of_eq (Bank.graft_cost ..)) (Nat.add_le_add_left cost _)⟩

end Cells
end ThinMatmul.BatchBuilder
