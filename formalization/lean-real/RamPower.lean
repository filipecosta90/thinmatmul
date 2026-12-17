import RamVector

/-! A single rectangular array of numeric instructions suffices for
all powers. Recursive calls shrink the three dimensions simultaneously.
The adapter for a requested smaller shape reads or writes by row-major
addresses and supplies zeros on the padded fringe. -/
namespace ThinMatmul.WordRAM
open PackedRam (width width_bounds lanes lane_bits blocks blocks_bounds blocks_min)
open Finset (range)

variable {A B : Type} {s t n m N h u v C : ℕ}
variable [AddCommGroup A]
variable {g : ℕ}

open Straight
variable {I J O : Type} {a b c W : ℕ} {l : List (Digit A)} {p : Chip C}
open scoped Classical
noncomputable section

open PackedRam (rowOrder adjacent left matrix)
open Copies (major minor combine join_split)
variable {d e f : ℕ}

def Program.raise (F : Program) (p : Chip C) (W : ℕ) (r : ROM) (a b c : ℕ) :
    ℕ → Subroutine
  | 0 => fun X Y => [p.mul.eval W r (lookup X 0) (lookup Y 0)]
  | t+1 => F.tile p W r a b c (a^t) (b^t) (c^t) (F.raise p W r a b c t)

theorem unit_vector (x : Grid 1 1 → A) :
    encoded l x = [load 1 (x (0,0)) l] := by
  unfold encoded addresses
  rfl

theorem unit_mul (μ : A →+ A →+ A) (x y : Grid 1 1 → A) :
    matrix (bi μ) x y (0,0) = μ (x (0,0)) (y (0,0)) := by
  simp [matrix,bi,List.finRange]

theorem raise_correct (D : Instance l) (good : p.Correct W h l)
    (ha : 0 < a) (hc : 0 < c) (Q : MM a b c) (ok : Q.Correct) (t : ℕ) :
    ((machine Q).raise p W (p.init.setup W h D.input) a b c t).Computes D
      (a^t) (b^t) (c^t) := by
  induction t with
  | zero =>
    simp only [pow_zero]
    intro x y
    rw [Program.raise,unit_vector,unit_vector,unit_vector,unit_mul]
    exact congrArg (fun u => [u]) ((good D).2.2.2 _ _)
  | succ t ih =>
    rw [Program.raise,pow_succ',pow_succ',pow_succ']
    exact tile_correct D good (Nat.pow_pos ha) (Nat.pow_pos hc) Q ok _ ih

def adjust (a b d e : ℕ) (X : List ℕ) :=
  rowOrder fun o : Grid d e =>
    if o.1.val < a ∧ o.2.val < b then grab X b o.1.val o.2.val else 0

def border (d e : ℕ) (x : Grid a b → A) (o : Grid d e) :=
  if h : o.1.val < a ∧ o.2.val < b then x (⟨_,h.1⟩,⟨_,h.2⟩) else 0

theorem adjust_eq (d e : ℕ) (x : Grid a b → A) :
    adjust a b d e (encoded l x) = encoded l (border d e x) := by
  rw [adjust,show encoded l (border d e x) = rowOrder (fun i => load 1 (border d e x i) l)
      from row_apply _]
  apply congrArg rowOrder
  funext i
  unfold border
  split
  · next hi => exact grab_encoded x ⟨_,hi.1⟩ ⟨_,hi.2⟩
  · simp

theorem cropped (ha : a ≤ d) (hb : b ≤ e) (hc : c ≤ f)
    (μ : A →+ A →+ A) (x : Grid a b → A) (y : Grid b c → A) :
    border a c (matrix (bi μ) (border d e x) (border e f y)) = matrix (bi μ) x y := by
  funext i
  have h : i.1.val < d ∧ i.2.val < f :=
    ⟨i.1.isLt.trans_le ha,i.2.isLt.trans_le hc⟩
  rw [border,dite_eq_left h]
  let z := fun j : Fin b => μ (x (i.1,j)) (y (j,i.2))
  let v := fun j => if hj : j < b then z ⟨j,hj⟩ else 0
  refine Eq.trans ?_ ((Panel.total_fin e v).trans (Panel.total_pad hb z))
  unfold matrix Panel.total
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  by_cases hit : j.val < b
  · simp [border,hit,bi,z,v,i.1.isLt,i.2.isLt]
  · simp [border,hit,bi,v]

def Program.adapt (F : Program) (p : Chip C) (W : ℕ) (r : ROM)
    (a b c t d e f : ℕ) : Subroutine :=
  fun X Y =>
    adjust (a^t) (c^t) d f (F.raise p W r a b c t (adjust d e (a^t) (b^t) X)
      (adjust e f (b^t) (c^t) Y))

theorem adapt_correct (D : Instance l) (good : p.Correct W h l)
    (ha : 0 < a) (hc : 0 < c) (Q : MM a b c) (ok : Q.Correct) (t : ℕ)
    (rows : d ≤ a^t) (inner : e ≤ b^t) (cols : f ≤ c^t) :
    ((machine Q).adapt p W (p.init.setup W h D.input) a b c t d e f).Computes D d e f := by
  intro x y
  rw [Program.adapt,adjust_eq,adjust_eq,raise_correct D good ha hc Q ok t _ _,adjust_eq,
    cropped rows inner cols]

end
end ThinMatmul.WordRAM
