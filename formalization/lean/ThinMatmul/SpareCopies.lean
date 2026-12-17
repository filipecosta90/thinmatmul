import Std

/-!
# Spare copies, Lemma F.1

A block is an I-indexed vector. The implementation uses two disjoint
matchings of adjacent blocks, indexed from zero. The padded position h
is real storage during both matchings. All maps act on every block,
including the spare, and work over any commutative ring.
-/

namespace ThinMatmul.SpareCopies
open Lean.Grind
universe u
variable {K : Type u} [CommRing K] {I : Type} {h : Nat}

abbrev Vec (K : Type u) (I : Type) := I → K
abbrev Op (K : Type u) (I : Type) := Vec K I → Vec K I
abbrev Slots (h : Nat) (I : Type) := Fin (h+1) × I

def plus (x y : Vec K I) : Vec K I := fun i => x i + y i
def minus (x y : Vec K I) : Vec K I := fun i => x i - y i
def opposite (x : Vec K I) : Vec K I := fun i => -x i
def scale (a : K) (x : Vec K I) : Vec K I := fun i => a * x i

structure Linear {J : Type} (f : Vec K I → Vec K J) : Prop where
  add : ∀ x y, f (plus x y) = plus (f x) (f y)
  mul : ∀ a x, f (scale a x) = scale a (f x)

theorem Linear.zero {J : Type} {f : Vec K I → Vec K J} (hf : Linear f) : f (fun _ => 0) = (fun _ => 0) := by
  have e : ∀ {I : Type} (v : Vec K I), scale 0 v = (fun _ => 0) := fun {_} v => funext fun i => Semiring.zero_mul (v i)
  simpa only [e] using hf.mul 0 (fun _ => 0)

theorem Linear.neg {J : Type} {f : Vec K I → Vec K J} (hf : Linear f) (x : Vec K I) :
    f (opposite x) = opposite (f x) := by
  have e : ∀ {I : Type} (v : Vec K I), scale (-1) v = opposite v := by
    intro I v; funext i; simp [scale, opposite, Ring.neg_mul, Semiring.one_mul]
  simpa only [e] using hf.mul (-1) x

theorem Linear.comp {J P : Type} {f : Vec K J → Vec K P} {g : Vec K I → Vec K J} (hf : Linear f) (hg : Linear g) :
    Linear (f ∘ g) :=
  ⟨fun x y => by simp only [Function.comp_apply, hf.add, hg.add],
   fun a x => by simp only [Function.comp_apply, hf.mul, hg.mul]⟩

structure Iso (K : Type u) (I : Type) [CommRing K] where
  f : Op K I
  g : Op K I
  lf : Linear f
  lg : Linear g
  fg : ∀ x, f (g x) = x
  gf : ∀ x, g (f x) = x

namespace Iso
variable (A : Iso K I)

def power : Nat → Iso K I
  | 0 => ⟨id,id,⟨fun _ _ => rfl, fun _ _ => rfl⟩,
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩, fun _ => rfl, fun _ => rfl⟩
  | n+1 =>
    let B := power n
    ⟨A.f ∘ B.f, B.g ∘ A.g, A.lf.comp B.lf, B.lg.comp A.lg,
      fun x => by simp only [Function.comp_apply, B.fg, A.fg],
      fun x => by simp only [Function.comp_apply, A.gf, B.gf]⟩

theorem succ_f (n : Nat) (x : Vec K I) :
    (A.power (n+1)).f x = A.f ((A.power n).f x) := rfl

theorem succ_right (n : Nat) (x : Vec K I) :
    (A.power (n+1)).f x = (A.power n).f (A.f x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [succ_f A (n+1), ih, succ_f A n (A.f x)]

theorem telescope (n : Nat) (x : Vec K I) :
    (A.power (n+1)).f ((A.power n).g x) = A.f x ∧
    (A.power n).g ((A.power (n+1)).f x) = A.f x := by
  constructor
  · rw [succ_f, (A.power n).fg]
  · rw [succ_right, (A.power n).gf]

/-- Signed swap, upper shear, lower shear, upper shear. -/
theorem shear_pair (x y : Vec K I) :
    let u := plus (opposite y) (A.f x)
    let v := minus x (A.g u)
    plus u (A.f v) = A.f x ∧ v = A.g y := by
  dsimp only
  have v : minus x (A.g (plus (opposite y) (A.f x))) = A.g y := by
    rw [A.lg.add, A.lg.neg, A.gf]
    funext i
    simp only [minus, plus, opposite]
    grind
  rw [v, A.fg]
  refine ⟨?_, rfl⟩
  funext i
  simp only [plus, opposite]
  grind

end Iso

/-- Colour p selects pairs with left endpoint of parity p. -/
def left (p : Nat) (i : Fin (h+1)) : Prop := i.val < h ∧ i.val % 2 = p
def right (p : Nat) (i : Fin (h+1)) : Prop := 0 < i.val ∧ (i.val - 1) % 2 = p
instance (p : Nat) (i : Fin (h+1)) : Decidable (left p i) := by unfold left; infer_instance
instance (p : Nat) (i : Fin (h+1)) : Decidable (right p i) := by unfold right; infer_instance

def next (i : Fin (h+1)) : Fin (h+1) := ⟨min h (i.val+1), by omega⟩
def prev (i : Fin (h+1)) : Fin (h+1) := ⟨i.val-1, by omega⟩

theorem disjoint (p : Nat) (i : Fin (h+1)) : left p i → ¬right p i := by
  unfold left right
  omega

theorem paired (p : Nat) {i : Fin (h+1)} (hi : left p i) :
    right p (next i) ∧ prev (next i) = i ∧ (next i).val = i.val + 1 := by
  unfold left at hi
  simp only [right, next, prev, Fin.ext_iff]
  omega

theorem paired' (p : Nat) {i : Fin (h+1)} (hi : right p i) :
    left p (prev i) ∧ next (prev i) = i ∧ (prev i).val + 1 = i.val := by
  unfold right at hi
  simp only [left, next, prev, Fin.ext_iff]
  omega

def slice (x : Vec K (Slots h I)) (i : Fin (h+1)) : Vec K I := fun j => x (i,j)

variable (A : Iso K I) (p : Nat)

def swap (p : Nat) (x : Vec K (Slots h I)) : Vec K (Slots h I) := fun z =>
  if left p z.1 then -x (next z.1, z.2)
  else if right p z.1 then x (prev z.1, z.2) else x z

def upper (x : Vec K (Slots h I)) : Vec K (Slots h I) := fun z =>
  if left p z.1 then x z + (A.power (z.1.val+1)).f (slice x (next z.1)) z.2 else x z

def lower (x : Vec K (Slots h I)) : Vec K (Slots h I) := fun z =>
  if right p z.1 then x z - (A.power z.1.val).g (slice x (prev z.1)) z.2 else x z

def matching (x : Vec K (Slots h I)) : Vec K (Slots h I) :=
  upper A p (lower A p (upper A p (swap p x)))

variable (x : Vec K (Slots h I)) (i : Fin (h+1))

theorem slice_upper :
    slice (upper A p x) i =
    if left p i then plus (slice x i) ((A.power (i.val+1)).f (slice x (next i)))
    else slice x i := by
  funext j
  by_cases hl : left p i <;> simp [upper, slice, hl, plus]

theorem slice_lower :
    slice (lower A p x) i =
    if right p i then minus (slice x i) ((A.power i.val).g (slice x (prev i)))
    else slice x i := by
  funext j
  by_cases hr : right p i <;> simp [lower, slice, hr, minus]

theorem matching_pair (hi : left p i) :
    slice (matching A p x) i = (A.power (i.val+1)).f (slice x i) ∧
    slice (matching A p x) (next i) = (A.power (i.val+1)).g (slice x (next i)) := by
  obtain ⟨hr, ht, hv⟩ := paired p hi
  have nl := disjoint p i hi
  have nr : ¬left p (next i) := fun h => disjoint p _ h hr
  have sx : slice (swap p x) i = opposite (slice x (next i)) := by
    funext j; simp [slice, swap, hi, opposite]
  have sy : slice (swap p x) (next i) = slice x i := by
    funext j; simp [slice, swap, nr, hr, ht]
  simp only [matching, slice_upper, slice_lower, hi, nl, nr, hr,
    ite_true, ite_false, ht, hv, sx, sy]
  exact (A.power (i.val+1)).shear_pair _ _

theorem matching_eval :
    slice (matching A p x) i =
      if left p i then (A.power (i.val+1)).f (slice x i)
      else if right p i then (A.power i.val).g (slice x i)
      else slice x i := by
  split
  · exact (matching_pair A p x i ‹_›).1
  · rename_i nl
    split
    · rename_i h
      obtain ⟨hl, ht, hv⟩ := paired' p h
      simpa only [ht, hv] using (matching_pair A p x (prev i) hl).2
    · rename_i nr
      simp only [matching, slice_upper, slice_lower, nl, nr, ite_false]
      funext j; simp [slice, swap, nl, nr]

/-- Both orders of the two matchings give the same diagonal operation,
including the inverse power on the spare block. -/
theorem two_matchings (q : Nat) (hp : p < 2) (hq : q < 2) (hne : p ≠ q) :
    slice (matching A p (matching A q x)) i =
      if i.val < h then A.f (slice x i) else (A.power h).g (slice x i) := by
  simp only [matching_eval]
  have t := A.telescope i.val (slice x i)
  by_cases e : i.val = 0
  · have lt : ∀ a, ¬right a i := by intro a; unfold right; omega
    simp only [lt, ite_false]
    by_cases z : h = 0
    · have no : ∀ a, ¬left a i := by intro a; unfold left; omega
      simp only [no, ite_false, show ¬i.val < h by omega]
      rw [show (A.power h).g = id by rw [z]; rfl]
      rfl
    repeat' first | split | (unfold left at *; omega) | (simp only [e]; rfl)
  · by_cases el : i.val < h
    · simp only [el, ite_true]
      repeat' first | split | exact t.1 | exact t.2 | (simp only [left, right] at *; omega)
    · have ei : i.val = h := by omega
      have lt : ∀ a, ¬left a i := fun _ h => el h.1
      simp only [lt, ite_false, el]
      repeat' first | split | (rw [ei]) | (simp only [right] at *; omega)

theorem commute :
    matching A 0 (matching A 1 x) = matching A 1 (matching A 0 x) := by
  funext z
  exact congrFun ((two_matchings A 0 x z.1 1 (by decide) (by decide) (by decide)).trans
    (two_matchings A 1 x z.1 0 (by decide) (by decide) (by decide)).symm) z.2

def pad (v : Vec K (Fin h × I)) : Vec K (Slots h I) := fun z =>
  if hi : z.1.val < h then v (⟨z.1.val,hi⟩,z.2) else 0

def repeatMap (f : Op K I) (v : Vec K (Fin h × I)) : Vec K (Fin h × I) :=
  fun z => f (fun j => v (z.1,j)) z.2

def perform (A : Iso K I) (h : Nat) : Op K (Slots h I) :=
  matching A 1 ∘ matching A 0

theorem one_factor (v : Vec K (Fin h × I)) :
    perform A h (pad v) = pad (repeatMap A.f v) := by
  funext z
  have e := congrFun (two_matchings A 1 (pad v) z.1 0
    (by decide) (by decide) (by decide)) z.2
  change perform A h (pad v) z = _
  by_cases live : z.1.val < h
  · have hs : slice (pad v) z.1 = fun j => v (⟨z.1.val,live⟩,j) := by
      funext j; simp [slice, pad, live]
    rw [ite_eq_left live, hs] at e
    simpa [live, pad, slice, perform, repeatMap] using e
  · have empty : slice (pad v) z.1 = (fun _ => 0) := by
      funext j; simp [slice, pad, live]
    rw [ite_eq_right live, empty, (A.power h).lg.zero] at e
    simpa [perform, pad, slice, live] using e

/-- For the upper shear, the source of every nontrivial arrow has
grade one. Unmatched copies have grade zero. -/
def upperGrade (p : Nat) (i : Fin (h+1)) := if right p i then 1 else 0
def lowerGrade (p : Nat) (i : Fin (h+1)) := if left p i then 1 else 0

theorem upper_grade (hi : left p i) :
    upperGrade p i = 0 ∧ upperGrade p (next i) = 1 ∧ i.val+1 ≤ h := by
  exact ⟨ite_eq_right (disjoint p i hi), ite_eq_left (paired p hi).1, hi.1⟩

theorem lower_grade (hi : right p i) :
    lowerGrade p i = 0 ∧ lowerGrade p (prev i) = 1 ∧ i.val ≤ h := by
  have hl : ¬left p i := fun h => disjoint p i h hi
  simp [lowerGrade, hl, (paired' p hi).1, Nat.le_of_lt_succ i.isLt]

/-- The underlying permutation of every signed swap is an involution. -/
def partner (p : Nat) (i : Fin (h+1)) :=
  if left p i then next i else if right p i then prev i else i

theorem involution : partner p (partner p i) = i := by
  by_cases hl : left p i
  · obtain ⟨hr,hp,_⟩ := paired p hl
    have hn : ¬left p (next i) := fun h => disjoint p _ h hr
    simp [partner, hl, hr, hn, hp]
  · by_cases hr : right p i
    · obtain ⟨hl',hp,_⟩ := paired' p hr
      simp [partner, hl, hr, hl', hp]
    · simp [partner, hl, hr]

theorem swap_signed (j : I) :
    swap p x (i,j) = if left p i then -x (partner p i,j) else x (partner p i,j) := by
  unfold swap partner
  dsimp only
  repeat' first | rfl | split

theorem swap_linear : Linear (swap (I := I) (K := K) (h := h) p) := by
  constructor
  · intro x y; funext z
    simp only [swap, plus]
    repeat' first | rfl | split | grind
  · intro a x; funext z
    simp only [swap, scale]
    repeat' first | rfl | split | grind

theorem slice_plus (y : Vec K (Slots h I)) :
    slice (plus x y) i = plus (slice x i) (slice y i) := rfl

theorem slice_scale (a : K) : slice (scale a x) i = scale a (slice x i) := rfl

theorem upper_linear : Linear (upper (h := h) A p) := by
  constructor
  · intro x y; funext z
    simp only [upper, plus]
    split
    · have e := congrFun ((A.power (z.1.val+1)).lf.add
        (slice x (next z.1)) (slice y (next z.1))) z.2
      simp only [slice_plus] at ⊢
      simp only [plus] at e
      grind
    · rfl
  · intro a x; funext z
    simp only [upper, scale]
    split
    · have e := congrFun ((A.power (z.1.val+1)).lf.mul a (slice x (next z.1))) z.2
      simp only [slice_scale] at ⊢
      simp only [scale] at e
      grind
    · rfl

theorem lower_linear : Linear (lower (h := h) A p) := by
  constructor
  · intro x y; funext z
    simp only [lower, plus]
    split
    · have e := congrFun ((A.power z.1.val).lg.add
        (slice x (prev z.1)) (slice y (prev z.1))) z.2
      simp only [slice_plus] at ⊢
      simp only [plus] at e
      grind
    · rfl
  · intro a x; funext z
    simp only [lower, scale]
    split
    · have e := congrFun ((A.power z.1.val).lg.mul a (slice x (prev z.1))) z.2
      simp only [slice_scale] at ⊢
      simp only [scale] at e
      grind
    · rfl

theorem matching_linear : Linear (matching (h := h) A p) :=
  (upper_linear A p).comp ((lower_linear A p).comp
    ((upper_linear A p).comp (swap_linear p)))

theorem scale_linear (a : K) : Linear (scale (I := I) a) := by
  constructor
  · intro x y; funext i; simp only [scale, plus]; grind
  · intro b x; funext i; simp only [scale]; grind

theorem scale_scale (a b : K) (v : Vec K I) :
    scale a (scale b v) = scale (a*b) v := by
  funext j; simp only [scale]; grind

theorem pad_linear : Linear (pad (K := K) (I := I) (h := h)) := by
  constructor
  · intro x y; funext z; simp only [pad, plus]; split <;> grind
  · intro a x; funext z; simp only [pad, scale]; split <;> grind

theorem repeat_linear {f : Op K I} (hf : Linear f) : Linear (repeatMap (h := h) f) := by
  constructor
  · intro x y; funext z
    exact congrFun (hf.add (fun j => x (z.1,j)) (fun j => y (z.1,j))) z.2
  · intro a x; funext z
    exact congrFun (hf.mul a (fun j => x (z.1,j))) z.2

/-- Scale all three shear steps by a, including untouched positions.
The signed swap needs no clearing. -/
def clearedMatching (a : K) (v : Vec K (Slots h I)) : Vec K (Slots h I) :=
  scale a (upper A p (scale a (lower A p (scale a (upper A p (swap p v))))))

theorem cleared_eval (a : K) : clearedMatching A p a x = scale (a^3) (matching A p x) := by
  unfold clearedMatching matching
  rw [(lower_linear A p).mul, scale_scale, (upper_linear A p).mul, scale_scale]
  congr 1
  grind

def cleared (A : Iso K I) (h : Nat) (a : K) : Op K (Slots h I) :=
  clearedMatching A 1 a ∘ clearedMatching A 0 a

theorem cleared_scale (a : K) :
    cleared A h a x = scale (a^6) (perform A h x) := by
  unfold cleared perform
  rw [Function.comp_apply, Function.comp_apply, cleared_eval, cleared_eval,
    (matching_linear A 1).mul, scale_scale, ← Semiring.pow_add]

theorem cleared_factor (v : Vec K (Fin h × I)) (a : K) :
    cleared A h a (pad v) = scale (a^6) (pad (repeatMap A.f v)) := by
  rw [cleared_scale, one_factor]

end ThinMatmul.SpareCopies
