import ThinMatmul.PackedRestrictionRows
import ThinMatmul.PackedRestrictionCheck

/-!
Convolution tensor on all columns. Leg a supplies x in its own
columns, y in columns held by a−1, and z in columns held by a+1.
The latter is placed at the local packed integer plus the requested
return coordinate. On diagonal histories the convolution is a dot.
-/
namespace ThinMatmul.PackedRestriction
open Lean.Grind MultiTensor PackedHistory
open PackedDigit (cross cross_nodup)
universe u
variable {K : Type u} [CommRing K] {d B : Nat} {l : List Batch} {L : Dimensions}

abbrev Dot := Row × Row

def returning (d : Nat) (L : Dimensions) (a : Fin 3) :=
  cross (box (L (a+2)) d) (box (L (a+1)) d)

def positions (d : Nat) (A L : Dimensions) (a : Fin 3) :=
  cross (box (A a) d) (cross (box (L (a+2)) d) (box (plus A L (a+1)) d))

theorem positions_nd (d : Nat) (A L : Dimensions) (a : Fin 3) :
    (positions d A L a).Nodup :=
  cross_nodup (box_nd _ _) (cross_nodup (box_nd _ _) (box_nd _ _))

def place (B : Nat) (h : History l) (a : Fin 3) (q : Dot) : Slot :=
  (numbers B empty h a, q.1, fun i => numbers B empty h (a+1) i + q.2 i)

theorem place_mem (hb : 4 ≤ B) (enough : Wide B l d) (h : History l)
    (a : Fin 3) (q : Dot) (hq : q ∈ returning d L a) :
    place B h a q ∈ positions d (sizes B l) L a :=
  mem_pair (packed_in hb enough h a) (mem_pair (member hq).1
    (sum_in (packed_in hb enough h (a+1)) (member hq).2))

def first (u : Triple Slot) : Integers := fun a => (u a).1
def second (u : Triple Slot) : Integers := fun a => (u (a+1)).2.1
def third (u : Triple Slot) : Integers := fun a => (u (a+2)).2.2

theorem plus12 (a : Fin 3) : a+1+2 = a := (show ∀ a : Fin 3, a+1+2 = a by decide) a
theorem plus21 (a : Fin 3) : a+2+1 = a := (show ∀ a : Fin 3, a+2+1 = a by decide) a

theorem unpack (u : Triple Slot) : slots (first u) (second u) (third u) = u := by
  funext a
  simp only [slots,first,second,third,plus21,plus12]

def ys (q : Triple Dot) : Integers := fun a => (q (a+1)).1
def ws (q : Triple Dot) : Integers := fun a => (q (a+2)).2

def placed (B : Nat) (x : Triple (History l)) (q : Triple Dot) : Triple Slot :=
  fun a => place B (x a) a (q a)

theorem placed_first (B : Nat) (x : Triple (History l)) (q : Triple Dot) :
    first (placed B x q) = inputs B empty x := rfl

theorem placed_second (B : Nat) (x : Triple (History l)) (q : Triple Dot) :
    second (placed B x q) = ys q := rfl

def Hit (u : Triple Slot) := third u = outputs (first u) (second u)

theorem hit_iff (B : Nat) (x : Triple (History l)) (q : Triple Dot) (h : Aligned x) :
    Hit (placed B x q) ↔ ys q = ws q := by
  have eq : third (placed B x q) = outputs (inputs B empty x) (ws q) := by
    funext a i
    simp only [third,placed,place,plus21,outputs,inputs,ws,h (a+2) a]
  rw [Hit,eq,placed_first,placed_second]
  constructor
  · intro e
    funext a i
    exact (Int.add_left_cancel (congrFun (congrFun e a) i)).symm
  · intro e; rw [e]

noncomputable def grid (K : Type u) [CommRing K] (d : Nat) (A L : Dimensions) : Tensor K := by
  classical
  exact ⟨Slot,Slot,Slot,positions d A L 0,positions d A L 1,positions d A L 2,
    fun a b c => if Hit (legs a b c) then 1 else 0⟩

noncomputable def dots (K : Type u) [CommRing K] (d : Nat) (L : Dimensions) : Tensor K := by
  classical
  exact ⟨Dot,Dot,Dot,returning d L 0,returning d L 1,returning d L 2,
    fun a b c => if ys (legs a b c) = ws (legs a b c) then 1 else 0⟩

theorem grid_nd (K : Type u) [CommRing K] (d : Nat) (A L : Dimensions) :
    (grid K d A L).Distinct :=
  ⟨positions_nd _ _ _ _,positions_nd _ _ _ _,positions_nd _ _ _ _⟩

theorem dots_nd (K : Type u) [CommRing K] (d : Nat) (L : Dimensions) :
    (dots K d L).Distinct :=
  ⟨cross_nodup (box_nd _ _) (box_nd _ _),cross_nodup (box_nd _ _) (box_nd _ _),
    cross_nodup (box_nd _ _) (box_nd _ _)⟩

theorem grid_coeff (d : Nat) (A L : Dimensions) (u : Triple Slot) :
    (grid K d A L).coeff (u 0) (u 1) (u 2) =
      @ite K (Hit u) (Classical.propDecidable _) 1 0 := by
  classical
  change (if Hit (legs (u 0) (u 1) (u 2)) then (1:K) else 0) = _
  rw [legs_ext]

theorem grid_diagonal (B d : Nat) (A L : Dimensions) (x : Triple (History l)) (q : Triple Dot)
    (h : Aligned x) :
    let u := placed B x q
    (grid K d A L).coeff (u 0) (u 1) (u 2) = (dots K d L).coeff (q 0) (q 1) (q 2) := by
  classical
  dsimp only
  rw [grid_coeff]
  change _ = (if ys (legs (q 0) (q 1) (q 2)) = ws (legs (q 0) (q 1) (q 2))
    then (1:K) else 0)
  simp only [legs_ext,hit_iff B x q h]

end ThinMatmul.PackedRestriction
