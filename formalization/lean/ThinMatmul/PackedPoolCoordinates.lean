import ThinMatmul.PackedPoolAgreement
import ThinMatmul.LayerBasis

/-!
# Coordinates of a pooled dot

Number any list of radices by mixed radix expansion. The quotient
and all skipped digits form one common coordinate on the two sides.
Only the active digits change size. The entry map selects a prefix
of V and every coordinate of the common crop has its own returned
coordinate on each history.
-/
namespace ThinMatmul.PackedPool
open ThinMatmul.Layer (Numbering)
variable {m n H V : Nat} {I J : Type} {x y : History}

def digits : List Nat → Type
  | [] => Unit
  | n::l => Fin n × digits l

def product (f : Numbering I m) (g : Numbering J n) : Numbering (I × J) (m*n) where
  idx i := (Numbering.pair m n).idx (f.idx i.1,g.idx i.2)
  elt j := let q := (Numbering.pair m n).elt j
           (f.elt q.1,g.elt q.2)
  read i := by simp only [Numbering.read]
  put j := by simp only [Numbering.put]; exact (Numbering.pair m n).put j

def number : (l : List Nat) → Numbering (digits l) l.prod
  | [] => ⟨fun _ => (0 : Fin 1),fun _ => (),fun _ => rfl,fun i => Subsingleton.elim (0 : Fin 1) i⟩
  | n::l => product (Numbering.single n) (number l)

abbrev frozen (x : History) := (x.filter (fun a => a.2.isNone)).map Prod.fst
abbrev context (V : Nat) (x : History) := Fin (V/input x) × digits (frozen x)
abbrev incoming (V : Nat) (x : History) := context V x × digits ((active x).map Prod.fst)
abbrev returned (V : Nat) (x : History) := context V x × digits ((active x).map width)

def commonNumbering (V : Nat) (x : History) :
    Numbering (context V x) (V/input x * skipped x) :=
  product (Numbering.single _) (number _)

theorem inSize (V : Nat) (x : History) :
    V/input x * skipped x * input (active x) = entry V (input x) := by
  rw [Nat.mul_assoc,← (cancel_skips x).1]; rfl

theorem outSize (V : Nat) (x : History) :
    V/input x * skipped x * output (active x) = available V (input x) (output x) := by
  rw [Nat.mul_assoc,← (cancel_skips x).2]; rfl

def inNumbering (V : Nat) (x : History) :
    Numbering (incoming V x) (entry V (input x)) :=
  (product (commonNumbering V x) (number ((active x).map Prod.fst))).cast (inSize V x)

def outNumbering (V : Nat) (x : History) :
    Numbering (returned V x) (available V (input x) (output x)) :=
  (product (commonNumbering V x) (number ((active x).map width))).cast (outSize V x)

/-- Select exactly the incoming prefix, discarding the remainder. -/
def store (i : incoming V x) : Fin V :=
  Fin.castLE (Nat.div_mul_le_self V (input x)) ((inNumbering V x).idx i)

theorem store_injective : Function.Injective (@store V x) := by
  intro i j h
  apply (inNumbering V x).injected
  have e := congrArg Fin.val h
  exact Fin.ext e

theorem stored_iff (j : Fin V) :
    (∃ i : incoming V x, store i = j) ↔ j.val < entry V (input x) := by
  constructor
  · rintro ⟨i,rfl⟩
    exact ((inNumbering V x).idx i).isLt
  · intro h
    refine ⟨(inNumbering V x).elt ⟨_,h⟩,?_⟩
    rw [store,Numbering.put]
    exact Fin.ext rfl

/-- Read a cropped coordinate, keeping both the quotient and skipped
digits available for use unchanged in the incoming dot. -/
def fetch (fit : m ≤ available V (input x) (output x)) (j : Fin m) : returned V x :=
  (outNumbering V x).elt (Fin.castLE fit j)

theorem fetch_index (fit : m ≤ available V (input x) (output x)) (j : Fin m) :
    (outNumbering V x).idx (fetch fit j) = Fin.castLE fit j :=
  (outNumbering V x).put _

theorem fetch_injective (fit : m ≤ available V (input x) (output x)) :
    Function.Injective (fetch fit) := by
  intro i j eq
  have h := congrArg (outNumbering V x).idx eq
  rw [fetch_index,fetch_index] at h
  have e := congrArg Fin.val h
  exact Fin.ext e

theorem fetched_iff (fit : m ≤ available V (input x) (output x)) (i : returned V x) :
    (∃ j, fetch fit j = i) ↔ ((outNumbering V x).idx i).val < m := by
  constructor
  · rintro ⟨j,rfl⟩
    rw [fetch_index]
    exact j.isLt
  · intro h
    refine ⟨⟨_,h⟩,?_⟩
    exact (outNumbering V x).read i

/-- A common crop indexes a distinct returned position on each
other history, even when their numbers of skipped digits differ. -/
theorem common_coordinates (hH : 2 ≤ H) (hx : Valid x) (hy : Valid y)
    (same : Same x y) (room : H*input y < V) :
    ∃ pick : Fin (result H V x) → returned V y, Function.Injective pick ∧
      ∀ j, ((outNumbering V y).idx (pick j)).val = j.val := by
  have fit := (common_crop H V hH hx hy same room).2
  exact ⟨fetch fit,fetch_injective fit,fun j => by rw [fetch_index,Fin.val_castLE]⟩

end ThinMatmul.PackedPool
