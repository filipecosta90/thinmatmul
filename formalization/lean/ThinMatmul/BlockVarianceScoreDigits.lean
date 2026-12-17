import ThinMatmul.BlockVariance
import ThinMatmul.WindowExecution

/-!
# From the residue schedule to the split digit law

The routing code uses dependent functions for labels. The variance
calculation uses nested pairs. Their enumerations agree in order, so
every coordinate of the routed score uses the corresponding bias.
-/
namespace ThinMatmul
open Lean.Grind Std GradedMoments BlockVariance
attribute [local instance] Semiring.natCast
universe u v
variable {A : Type v} [Field A] [LE A] [LT A] [LawfulOrderLT A] [IsLinearOrder A]
  [OrderedRing A] {N m n d τ : Nat}

def BlockVariance.mean (A : Type v) [Field A] [LE A] [LT A] [LawfulOrderLT A]
    [IsLinearOrder A] [OrderedRing A] (l : List BlockVariance.Move) :=
  (l.map (fun x => (x.digit A).bit.p)).sum

namespace ReaderResidue.Digits

def tail (D : Digits N (m+1)) : Digits N m where
  second i := D.second i.succ
  n i := D.n i.succ
  pos i := D.pos i.succ
  small i := D.small i.succ

def move (D : Digits N m) (i : Fin m) : BlockVariance.Move :=
  ⟨D.n i-1,D.second i⟩

def moves : {m : Nat} → Digits N m → List BlockVariance.Move
  | 0,_ => []
  | _+1,D => D.move 0 :: D.tail.moves

private def adjust (s : Bool) (n : Nat) (hp : 0 < n) :
    ReaderSwap.Digit s n → ReaderSwap.Digit s (n-1+1) :=
  fun x => (Nat.sub_add_cancel hp).symm ▸ x

private theorem adjust_flag (s : Bool) (n : Nat) (hp : 0 < n) (x : ReaderSwap.Digit s n) :
    (adjust s n hp x).fst = x.fst := by
  cases n with
  | zero => omega
  | succ n => rfl

def convert (D : Digits N m) (i : Fin m) : D.Value i → (D.move i).Slot :=
  adjust _ _ (D.pos i)

theorem convert_grade (D : Digits N m) (i : Fin m) (x : D.Value i) :
    ReaderSwap.grade (D.move i).second (D.convert i x).fst = ReaderSwap.grade (D.second i) x.fst :=
  congrArg (ReaderSwap.grade (D.second i)) (adjust_flag _ _ _ x)

private theorem adjust_rows (s : Bool) (n : Nat) (hp : 0 < n) :
    (((List.finRange (ReaderSwap.width s false n)).map
      (fun i => (⟨false,i⟩ : ReaderSwap.Digit s n)) ++
      (List.finRange (ReaderSwap.width s true n)).map
      (fun i => (⟨true,i⟩ : ReaderSwap.Digit s n))).map (adjust s n hp)) =
        (BlockVariance.Move.rows ⟨n-1,s⟩).entries := by
  cases n with
  | zero => omega
  | succ n =>
    change List.map (id : ReaderSwap.Digit s (n+1) → _) _ = _
    rw [List.map_id]
    rfl

theorem values_order (D : Digits N m) (i : Fin m) :
    (D.values i).map (D.convert i) = (D.move i).rows.entries :=
  adjust_rows _ _ (D.pos i)

def toTuple : {m : Nat} → (D : Digits N m) → D.Labels → Tuple D.moves
  | 0,_,_ => ()
  | _+1,D,x => (D.convert 0 (x 0),D.tail.toTuple (fun i => x i.succ))

def join (D : Digits N (m+1)) (z : D.Value 0 × D.tail.Labels) : D.Labels :=
  Fin.cases (motive := D.Value) z.1 z.2

def axis (D : Digits N m) (i : Fin m) : Schedule (D.Value i) := ⟨D.values i,D.covers i⟩

theorem schedule_step (D : Digits N (m+1)) :
    D.schedule.entries = ((D.axis 0).pair D.tail.schedule).entries.map D.join := by rfl

theorem tuple_order (D : Digits N m) :
    D.schedule.entries.map D.toTuple = (tuples D.moves).entries := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [schedule_step]
    change _ = ((D.move 0).rows.pair (tuples D.tail.moves)).entries
    simp only [Schedule.pair]
    rw [← ih D.tail,← values_order]
    simp only [axis,List.map_map,List.map_flatMap,List.flatMap_map,Function.comp_def,
      join,toTuple]
    erw [List.map_flatMap]
    congr 1
    funext a
    erw [List.map_map]
    rfl

theorem schedule_nd (D : Digits N m) : D.schedule.entries.Nodup := by
  have h : (D.schedule.entries.map D.toTuple).Nodup := by rw [tuple_order]; exact tuples_nd _
  exact List.Pairwise.of_map D.toTuple (fun _ _ ne e => ne (congrArg D.toTuple e)) h

theorem score_step (D : Digits N (m+1)) (x : D.Labels) :
    D.score x = D.gradeAt x 0 + D.tail.score (fun i => x i.succ) := by
  rw [score,List.finRange_succ,List.map_cons,List.sum_cons,List.map_map]
  rfl

def centeredScore (D : Digits N m) (A : Type v) [Field A] [LE A] [LT A] [LawfulOrderLT A]
    [IsLinearOrder A] [OrderedRing A] (x : D.Labels) := (D.score x:A) - mean A D.moves

theorem centered_eq (D : Digits N m) (x : D.Labels) :
    D.centeredScore A x = center A D.moves (D.toTuple x) := by
  induction m with
  | zero => simp [centeredScore,score,toTuple,moves,mean,center,Semiring.natCast_zero]; grind
  | succ m ih =>
    change _ = center A D.tail.moves (D.tail.toTuple (fun i => x i.succ)) +
      (D.move 0).centered A (D.convert 0 (x 0))
    erw [← ih D.tail,centeredScore,score_step,Semiring.natCast_add,centeredScore,
      Move.centered,convert_grade]
    simp only [gradeAt,moves,mean,List.map_cons,List.sum_cons]
    grind

theorem centered_near (D : Digits N m) (k : Fin m) (x y : D.Labels) (h : y ∈ D.near k x) :
    D.centeredScore A y = D.centeredScore A x + 1 := by
  rw [centeredScore,centeredScore,D.raises k x y h,Semiring.natCast_succ]
  grind

theorem score_law (D : Digits N m) :
    D.schedule.entries.map (D.centeredScore A) = outcomes (digits A D.moves) := by
  rw [← uniform,← tuple_order,List.map_map]
  exact List.map_congr_left (fun x _ => D.centered_eq x)

theorem distributed (D : Digits N m) (hn : 0 < n) (ht : 0 < τ)
    (small : variance (bits A D.moves) ≤ (d:A)*(τ:A)^2) :
    Distributed (fun x => scale A n τ * D.centeredScore A x) (gap A n d) D.schedule.entries := by
  apply from_grades hn ht (normalize hn ht) (normalize_gap hn d) small
  rw [← score_law,List.map_map]
  exact List.Perm.refl _

end ReaderResidue.Digits
end ThinMatmul
