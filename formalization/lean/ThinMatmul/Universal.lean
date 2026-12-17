import ThinMatmul.Execution

/-!
# From integer identities to biadditive products (Section 5 and Appendix H)

The circuit syntax contains only zero, reads, addition and subtraction on
each linear leg. It is therefore enough to check a coordinate product
identity on the integer basis. The actual product may take its two inputs
and its output in three different abelian groups. IntModule is Lean's
abelian group with the canonical action of the integers.
-/

namespace ThinMatmul.Universal
open Lean.Grind
open Lean.Grind.IntModule Lean.Grind.AddCommMonoid Lean.Grind.AddCommGroup

universe u v w
variable {L R O : Type} {U : Type u} {V : Type v} {W : Type w}
variable [IntModule U] [IntModule V] [IntModule W]

structure Biadditive (U : Type u) (V : Type v) (W : Type w)
    [IntModule U] [IntModule V] [IntModule W] where
  apply : U → V → W
  left : ∀ a b c, apply (a + b) c = apply a c + apply b c
  right : ∀ a b c, apply a (b + c) = apply a b + apply a c

def linear (x : L → U) : Form L → U
  | .zero => 0
  | .read i => x i
  | .add f g => linear x f + linear x g
  | .sub f g => linear x f - linear x g

theorem linear_add (x y : L → U) (f : Form L) :
    linear (fun i => x i + y i) f = linear x f + linear y f := by
  induction f <;> simp only [linear, *] <;> grind

theorem linear_scale (x : L → Int) (a : U) (f : Form L) :
    linear (fun i => x i • a) f = f.eval x • a := by
  induction f <;> simp only [linear, Form.eval, *, add_zsmul, sub_zsmul, zero_zsmul]

theorem additive_scale (f : U → V) (h : ∀ x y, f (x+y) = f x + f y)
    (x : U) (n : Int) : f (n • x) = n • f x := by
  have hz : f 0 = 0 := by have := h 0 0; rw [add_zero] at this; grind
  have nat : ∀ k : Nat, f ((k : Int) • x) = (k : Int) • f x := by
    intro k
    induction k with
    | zero => simp [zero_zsmul, hz]
    | succ k ih => rw [Int.natCast_add_one, add_zsmul, one_zsmul, h, ih,
                         add_zsmul, one_zsmul]
  match n with
  | (k : Nat) => exact nat k
  | -(k + 1 : Nat) =>
    rw [neg_zsmul, neg_zsmul, ← nat]
    have := h (-(((k+1 : Nat) : Int) • x)) (((k+1 : Nat) : Int) • x)
    rw [neg_add_cancel, hz] at this
    grind

variable (μ : Biadditive U V W)

theorem product_scale (a : U) (b : V) (i j : Int) :
    μ.apply (i • a) (j • b) = (i*j) • μ.apply a b := by
  rw [additive_scale (fun x => μ.apply x (j • b)) (fun x y => μ.left x y _),
      additive_scale (μ.apply a) (μ.right a), mul_zsmul]

def eval (C : Circuit L R O) (x : L → U) (y : R → V) (o : O) : W :=
  linear (fun g => μ.apply (linear x (C.left g)) (linear y (C.right g))) (C.decode o)

theorem eval_scale (C : Circuit L R O) (x : L → Int) (y : R → Int)
    (a : U) (b : V) (o : O) :
    eval μ C (fun i => x i • a) (fun j => y j • b) o = C.eval x y o • μ.apply a b := by
  unfold eval Circuit.eval
  simp only [linear_scale, product_scale]

theorem eval_add_left (C : Circuit L R O) (x x' : L → U) (y : R → V) (o : O) :
    eval μ C (fun i => x i + x' i) y o = eval μ C x y o + eval μ C x' y o := by
  unfold eval
  simp only [linear_add, μ.left]

theorem eval_add_right (C : Circuit L R O) (x : L → U) (y y' : R → V) (o : O) :
    eval μ C x (fun i => y i + y' i) o = eval μ C x y o + eval μ C x y' o := by
  unfold eval
  simp only [linear_add, μ.right]


/-- One input coordinate, specified over the integers. -/
def unit [DecidableEq L] (i j : L) : Int := if j = i then 1 else 0

/-- Additive maps on arrays agree everywhere if they agree on one coordinate
at a time. Repeated entries of a schedule cause no problem. -/
theorem by_coordinates [DecidableEq L] (s : Schedule L)
    (f g : (L → U) → V)
    (hf : ∀ x y, f (fun i => x i + y i) = f x + f y)
    (hg : ∀ x y, g (fun i => x i + y i) = g x + g y)
    (hu : ∀ i (a : U), f (fun j => unit i j • a) = g (fun j => unit i j • a))
    (x : L → U) : f x = g x := by
  suffices h : ∀ l : List L, ∀ y : L → U, (∀ i, i ∉ l → y i = 0) → f y = g y from
    h s.entries x (fun i h => False.elim (h (s.covers i)))
  intro l
  induction l with
  | nil =>
    intro y h
    have e : (fun i => y i + y i) = y := by
      funext i
      rw [h i (by simp), add_zero]
    have a := hf y y
    have b := hg y y
    rw [e] at a b
    grind
  | cons i l ih =>
    intro y h
    let z := fun j => if j = i then (0 : U) else y j
    have hz : ∀ j, j ∉ l → z j = 0 := by
      intro j hj
      unfold z
      split
      · rfl
      · rename_i hji; exact h j (by simp [hji, hj])
    have e : y = (fun j => (unit i j • y i) + z j) := by
      funext j
      by_cases he : j = i
      · subst j; simp [unit, z, one_zsmul, add_zero]
      · simp [unit, z, he, zero_zsmul, zero_add]
    exact (congrArg f e).trans (by rw [hf, hu, ih z hz, ← hg]; exact congrArg g e.symm)

/-- A finite list of ordered coordinate products models a target output. -/
def target (p : List (L × R)) (x : L → U) (y : R → V) : W :=
  (p.map fun ij => μ.apply (x ij.1) (y ij.2)).sum

def intTarget (p : List (L × R)) (x : L → Int) (y : R → Int) : Int :=
  (p.map fun ij => x ij.1 * y ij.2).sum

theorem target_scale (p : List (L × R)) (x : L → Int) (y : R → Int) (a : U) (b : V) :
    target μ p (fun i => x i • a) (fun j => y j • b) = intTarget p x y • μ.apply a b := by
  unfold target intTarget
  induction p with
  | nil => simp [zero_zsmul]
  | cons i p ih => simp only [List.map_cons, List.sum_cons]; rw [ih, product_scale, add_zsmul]

theorem target_add_left (p : List (L × R)) (x x' : L → U) (y : R → V) :
    target μ p (fun i => x i + x' i) y = target μ p x y + target μ p x' y := by
  unfold target
  induction p with
  | nil => simp [add_zero]
  | cons i p ih => simp only [List.map_cons, List.sum_cons]; rw [ih, μ.left]; grind

theorem target_add_right (p : List (L × R)) (x : L → U) (y y' : R → V) :
    target μ p x (fun i => y i + y' i) = target μ p x y + target μ p x y' := by
  unfold target
  induction p with
  | nil => simp [add_zero]
  | cons i p ih => simp only [List.map_cons, List.sum_cons]; rw [ih, μ.right]; grind

/-- Integer coefficient equality implies the same output under every biadditive
product. The choice of groups and product does not change the circuit. -/
theorem transfer [DecidableEq L] [DecidableEq R]
    (s : Schedule L) (t : Schedule R) (C : Circuit L R O) (o : O) (p : List (L × R))
    (h : ∀ i j, C.eval (unit i) (unit j) o = intTarget p (unit i) (unit j))
    (x : L → U) (y : R → V) :
    eval μ C x y o = target μ p x y := by
  refine by_coordinates s (fun z => eval μ C z y o) (fun z => target μ p z y)
    (fun a b => eval_add_left μ C a b y o) (fun a b => target_add_left μ p a b y) ?_ x
  intro i a
  let v := fun k => unit i k • a
  refine by_coordinates t (fun z => eval μ C v z o) (fun z => target μ p v z)
    (fun a b => eval_add_right μ C v a b o) (fun a b => target_add_right μ p v a b) ?_ y
  intro j b
  unfold v
  rw [eval_scale, target_scale, h]


/-- The coefficient pattern of one output of an n by n times n by two product. -/
def coordinates {n : Nat} (o : Columns n) : List (Square n × Columns n) :=
  (List.finRange n).map (fun k => ((o.1, k), (k, o.2)))

theorem two_columns_correct {n : Nat} (x : Square n → U) (y : Columns n → V)
    (o : Columns n) :
    eval μ (TwoColumns.circuit n) x y o =
      ((List.finRange n).map (fun k => μ.apply (x (o.1, k)) (y (k, o.2)))).sum := by
  have h : ∀ i j, (TwoColumns.circuit n).eval (unit i) (unit j) o =
      intTarget (coordinates o) (unit i) (unit j) := by
    intro i j
    rw [TwoColumns.correct]
    simp only [matmulTwo, dot, intTarget, coordinates, List.map_map, Function.comp_def]
  have he := transfer μ ((Schedule.fin n).pair (Schedule.fin n))
    ((Schedule.fin n).pair Schedule.bits) _ _ _ h x y
  simpa only [target, coordinates, List.map_map, Function.comp_def] using he

/-- One common program for every biadditive map. Its cost counts only
additions, subtractions and calls to that map. -/
theorem two_columns (n : Nat) :
    ∃ C : Circuit (Square n) (Columns n) (Columns n),
      2 * C.products ≤ 3*n*n + 33*n ∧ C.work ≤ 76*n*n ∧
      ∀ {A : Type u} {B : Type v} {D : Type w} [IntModule A] [IntModule B] [IntModule D]
        (m : Biadditive A B D) (x : Square n → A) (y : Columns n → B) (o : Columns n),
        eval m C x y o =
          ((List.finRange n).map (fun k => m.apply (x (o.1, k)) (y (k, o.2)))).sum := by
  refine ⟨TwoColumns.circuit n, TwoColumns.products_bound n, TwoColumns.work_bound n, ?_⟩
  intro A B D _ _ _ m x y o
  exact two_columns_correct m x y o

end ThinMatmul.Universal

