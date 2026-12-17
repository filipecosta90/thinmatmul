import ThinMatmul.ReaderSwapVariance
import ThinMatmul.GradedMomentsArray
import ThinMatmul.DenseNetwork

/-!
# Copy coordinates of the two reader classes

A move stores the offset u−2 and its orientation. Its digit uses
exactly the disjoint classes of the swap, with the same grade as
the transition lemma. We enumerate the full coordinates before
choosing a branch or deciding whether the split is active.
-/
namespace ThinMatmul.BlockVariance
open Lean.Grind Std GradedMoments
attribute [local instance] Semiring.natCast
universe v
variable {A : Type v} [Field A] [LE A] [LT A] [LawfulOrderLT A] [IsLinearOrder A]
  [OrderedRing A]

structure Move where
  offset : Nat
  second : Bool

namespace Move
variable (m : Move)

abbrev n := m.offset+1
abbrev Slot := ReaderSwap.Digit m.second m.n
def classRows (b : Bool) : List m.Slot :=
  (List.finRange (ReaderSwap.width m.second b m.n)).map (fun j => ⟨b,j⟩)

def rows : Schedule m.Slot where
  entries := m.classRows false ++ m.classRows true
  covers i := by
    obtain ⟨b,j⟩ := i
    cases b
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨_,List.mem_finRange j,rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_,List.mem_finRange j,rfl⟩)

theorem rows_size : m.rows.size = ReaderSwap.mass m.second m.n := by
  rw [Schedule.size,rows,List.length_append,classRows,classRows,List.length_map,
    List.length_map,List.length_finRange,List.length_finRange]
  exact ReaderSwap.sizes _ _

theorem rows_nd : m.rows.entries.Nodup := by
  have inside (b : Bool) : (m.classRows b).Nodup :=
    List.Pairwise.map _ (fun _ _ ne eq => ne (by cases eq; rfl)) (List.nodup_finRange _)
  refine List.nodup_append.mpr ⟨inside _,inside _,?_⟩
  intro i hi j hj e
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hi
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hj
  cases e

def flag (x : m.Slot) : Bool := decide (m.second = x.fst)

theorem count_true : (m.rows.entries.map m.flag).countP id = ReaderSwap.width m.second m.second m.n := by
  have h (b : Bool) : (m.classRows b).map m.flag =
      List.replicate (ReaderSwap.width m.second b m.n) (decide (m.second = b)) := by
    rw [classRows,List.map_map]
    change ((List.finRange _).map (fun _ => decide (m.second = b))) = _
    rw [List.map_const',List.length_finRange]
  rw [rows,List.map_append,h,h,List.countP_append]
  cases m.second <;> simp [List.countP_replicate]

def digit (A : Type v) [Field A] [LE A] [LT A] [LawfulOrderLT A] [IsLinearOrder A]
    [OrderedRing A] : Digit A where
  bit := ReaderSwap.bit A (Nat.succ_pos m.offset) m.second
  letters := m.rows.entries.map m.flag
  balance := by
    rw [m.count_true,List.length_map,← Schedule.size,m.rows_size,CommSemiring.mul_comm]
    exact ReaderSwap.probability (Nat.succ_pos m.offset) _

def centered (A : Type v) [Field A] [LE A] [LT A] [LawfulOrderLT A] [IsLinearOrder A]
    [OrderedRing A] (x : m.Slot) : A :=
  (ReaderSwap.grade m.second x.fst:A) - (m.digit A).bit.p

theorem as_flag (x : m.Slot) : m.centered A x = values (m.digit A) (m.flag x) := by
  unfold centered values flag ReaderSwap.grade
  split <;> simp_all [Semiring.natCast_zero,Semiring.natCast_one] <;> grind

theorem variance {base : Nat} (h : base ≤ m.n+1) :
    (m.digit A).bit.var * (base:A) ≤ 1 := by
  have lo := (Bit.var_range (m.digit A).bit).1
  refine Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_left
    (OrderedRing.natCast_le_natCast_of_le _ _ h) lo) ?_
  exact ReaderSwap.variance_digit (Nat.succ_pos m.offset) _

end Move

def Tuple : List Move → Type
  | [] => Unit
  | m::l => m.Slot × Tuple l

def tuples : (l : List Move) → Schedule (Tuple l)
  | [] => (⟨[()],by simp⟩ : Schedule Unit)
  | m::l => m.rows.pair (tuples l)

theorem tuples_nd (l : List Move) : (tuples l).entries.Nodup := by
  induction l with
  | nil => exact (show ([()] : List Unit).Nodup by simp)
  | cons m l ih => exact Dense.distinct_pair _ _ m.rows_nd ih

theorem tuples_size (l : List Move) :
    (tuples l).size = (l.map fun m => ReaderSwap.mass m.second m.n).prod := by
  induction l with
  | nil => rfl
  | cons m l ih =>
    change (m.rows.pair (tuples l)).size = _
    rw [Schedule.size_pair,Move.rows_size,ih,List.map_cons,List.prod_cons]

def center (A : Type v) [Field A] [LE A] [LT A] [LawfulOrderLT A] [IsLinearOrder A]
    [OrderedRing A] : (l : List Move) → Tuple l → A
  | [], _ => 0
  | m::l, x => center A l x.2 + m.centered A x.1

def digits (A : Type v) [Field A] [LE A] [LT A] [LawfulOrderLT A] [IsLinearOrder A]
    [OrderedRing A] (l : List Move) := l.map (fun m => m.digit A)

theorem uniform (A : Type v) [Field A] [LE A] [LT A] [LawfulOrderLT A] [IsLinearOrder A]
    [OrderedRing A] (l : List Move) :
    (tuples l).entries.map (center A l) = outcomes (digits A l) := by
  induction l with
  | nil => rfl
  | cons m l ih =>
    change ((m.rows.pair (tuples l)).entries.map (fun z => center A l z.2 + m.centered A z.1)) = outcomes (m.digit A :: digits A l)
    rw [outcomes,← ih]
    simp only [Schedule.pair,List.map_flatMap,List.map_map,Function.comp_def,Move.as_flag,
      Move.digit,List.flatMap_map]

end ThinMatmul.BlockVariance
