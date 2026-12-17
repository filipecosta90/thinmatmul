import ThinMatmul.BlockVarianceScoreDigits

/-!
# Independent digit words on the actual root list

Each reader has its own tuple length, digit alphabets, residue
parts and chronological list of splits. Concatenating their words
gives the full Cartesian label enumeration used in the shears.
-/
namespace ThinMatmul.BlockVariance
open Lean.Grind Std GradedMoments
open ThinMatmul.WindowShear (Labels allLabels)
open ThinMatmul.ReaderResidue (Digits Shape)
attribute [local instance] Semiring.natCast
universe u v
variable {A : Type v} [Field A] [LE A] [LT A] [LawfulOrderLT A] [IsLinearOrder A]
  [OrderedRing A] {K : Type u} [CommRing K] {N n d τ : Nat}

def concatenate : (l p : List Move) → Tuple l → Tuple p → Tuple (l++p)
  | [],_,_,y => y
  | _::l,p,x,y => (x.1,concatenate l p x.2 y)

theorem concatenate_rows (l p : List Move) :
    (tuples l).entries.flatMap (fun x =>
      (tuples p).entries.map (fun y => concatenate l p x y)) = (tuples (l++p)).entries := by
  induction l with
  | nil =>
    change ((tuples p).entries.map id ++ []) = (tuples p).entries
    rw [List.map_id,List.append_nil]
  | cons m l ih =>
    change ((m.rows.pair (tuples l)).entries.flatMap _) = (m.rows.pair (tuples (l++p))).entries
    simp only [Schedule.pair,← ih,List.map_flatMap,
      List.map_map,Function.comp_def,concatenate]
    erw [List.flatMap_assoc]
    congr 1
    funext x
    erw [List.flatMap_map]
    rfl

theorem concatenate_center (l p : List Move) (x : Tuple l) (y : Tuple p) :
    center A (l++p) (concatenate l p x y) = center A l x + center A p y := by
  induction l with
  | nil => exact (AddCommMonoid.zero_add _).symm
  | cons m l ih =>
    change center A (l++p) (concatenate l p x.2 y) + m.centered A x.1 =
      center A l x.2 + m.centered A x.1 + _
    rw [ih]
    grind

structure Reader (K : Type u) [CommRing K] (N : Nat) where
  large : 2 ≤ N
  m : Nat
  D : Digits N m
  shape : D.Labels → Shape N
  eq : DecidableEq (Sigma (Window.Point shape))
  splits : List (@Window.Split K _ N m D shape eq)

namespace Reader
def root (a : Reader K N) : WindowShear.Root K (N^192) :=
  @Window.Split.root K _ N a.m a.D a.shape a.eq a.large a.splits

def roots (l : List (Reader K N)) := l.map root

def moves (l : List (Reader K N)) := l.flatMap (fun a => a.D.moves)

def decode : (l : List (Reader K N)) → Labels (roots l) → Tuple (moves l)
  | [],_ => ()
  | a::l,x => concatenate a.D.moves (moves l) (a.D.toTuple x.1) (decode l x.2)

theorem order (l : List (Reader K N)) :
    (allLabels (roots l)).entries.map (decode l) = (tuples (moves l)).entries := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change ((a.D.schedule.pair (allLabels (roots l))).entries.map
      (fun x => concatenate a.D.moves (moves l) (a.D.toTuple x.1) (decode l x.2))) =
      (tuples (a.D.moves ++ moves l)).entries
    rw [← concatenate_rows,← a.D.tuple_order,← ih]
    simp only [Schedule.pair,List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def]

theorem labels_nd (l : List (Reader K N)) : (allLabels (roots l)).entries.Nodup := by
  have h : ((allLabels (roots l)).entries.map (decode l)).Nodup := by
    rw [order]; exact tuples_nd _
  exact List.Pairwise.of_map _ (fun _ _ ne e => ne (congrArg (decode l) e)) h

def centered (A : Type v) [Field A] [LE A] [LT A] [LawfulOrderLT A]
    [IsLinearOrder A] [OrderedRing A] :
    (l : List (Reader K N)) → Labels (roots l) → A
  | [],_ => 0
  | a::l,x => a.D.centeredScore A x.1 + centered A l x.2

theorem centered_eq (l : List (Reader K N)) (x : Labels (roots l)) :
    centered A l x = center A (moves l) (decode l x) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change a.D.centeredScore A x.1 + centered A l x.2 =
      center A (a.D.moves ++ moves l)
        (concatenate a.D.moves (moves l) (a.D.toTuple x.1) (decode l x.2))
    erw [concatenate_center,← ih]
    exact congrArg (fun y => y + _) (a.D.centered_eq x.1)

theorem law (l : List (Reader K N)) :
    (allLabels (roots l)).entries.map (centered A l) = outcomes (digits A (moves l)) := by
  rw [← uniform,← order,List.map_map]
  exact List.map_congr_left (fun x _ => centered_eq l x)

theorem distributed (l : List (Reader K N)) (hn : 0 < n) (ht : 0 < τ)
    (small : variance (bits A (moves l)) ≤ (d:A)*(τ:A)^2) :
    Distributed (fun x => scale A n τ * centered A l x) (gap A n d)
      (allLabels (roots l)).entries := by
  apply from_grades hn ht (normalize hn ht) (normalize_gap hn d) small
  rw [← law,List.map_map]
  exact List.Perm.refl _

/-- The relation changes exactly one digit at one root. -/
inductive Changes : (l : List (Reader K N)) →
    Labels (roots l) → Labels (roots l) → Prop where
  | here (a : Reader K N) (l : List (Reader K N)) (x y : a.D.Labels)
      (z : Labels (roots l)) (i : Fin a.m) (e : y ∈ a.D.near i x) :
      Changes (a::l) (x,z) (y,z)
  | later (a : Reader K N) (l : List (Reader K N)) (x : a.D.Labels)
      (s t : Labels (roots l)) (e : Changes l s t) : Changes (a::l) (x,s) (x,t)

theorem raises {l : List (Reader K N)} {x y : Labels (roots l)} (h : Changes l x y) :
    centered A l y = centered A l x + 1 := by
  induction h with
  | here a l x y z i e =>
    change a.D.centeredScore A y + centered A l z =
      a.D.centeredScore A x + centered A l z + 1
    rw [a.D.centered_near i x y e]
    grind
  | later a l x s t _ ih =>
    change a.D.centeredScore A x + centered A l t =
      a.D.centeredScore A x + centered A l s + 1
    rw [ih]
    grind

end Reader
end ThinMatmul.BlockVariance
