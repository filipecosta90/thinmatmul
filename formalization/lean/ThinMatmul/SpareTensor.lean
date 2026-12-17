import ThinMatmul.SpareCopies
import ThinMatmul.Circuit

/-!
# Tensorizing the two matchings in Lemma G.1

A factor has an arbitrary finite coordinate type and its own invertible
linear map. Every tensor stage processes the digits one after another.
The main equalities hold for arbitrary arrays, with no rank-one hypothesis.
-/

namespace ThinMatmul.SpareCopies
open Lean.Grind
universe u
variable {K : Type u} [CommRing K]
variable {I J M N P Q : Type}

def kron (f : Vec K I → Vec K M) (g : Vec K J → Vec K N)
    (x : Vec K (I × J)) : Vec K (M × N) :=
  fun z => f (fun i => g (fun j => x (i,j)) z.2) z.1

section Products

variable {f : Vec K I → Vec K M} {g : Vec K J → Vec K N}
         {r : Vec K M → Vec K P} {s : Vec K N → Vec K Q}

theorem kron_linear (hf : Linear f) (hg : Linear g) : Linear (kron f g) := by
  constructor
  · intro x y
    have e (i : I) (j : N) :
        g (fun k => plus x y (i,k)) j =
        g (fun k => x (i,k)) j + g (fun k => y (i,k)) j :=
      congrFun (hg.add (fun k => x (i,k)) (fun k => y (i,k))) j
    funext z
    unfold kron
    simp only [e]
    exact congrFun (hf.add (fun i => g (fun k => x (i,k)) z.2)
      (fun i => g (fun k => y (i,k)) z.2)) z.1
  · intro a x
    have e (i : I) (j : N) :
        g (fun k => scale a x (i,k)) j = a * g (fun k => x (i,k)) j :=
      congrFun (hg.mul a (fun k => x (i,k))) j
    funext z
    unfold kron
    simp only [e]
    exact congrFun (hf.mul a (fun i => g (fun k => x (i,k)) z.2)) z.1

theorem commute_rows (hf : Linear f) (hg : Linear g) (rows : Schedule I)
    (m : M) (n : N) (x : I → J → K) :
    f (fun i => g (x i) n) m = g (fun j => f (fun i => x i j) m) n := by
  classical
  suffices aux : ∀ l : List I, ∀ v : I → J → K, (∀ i, i ∉ l → v i = fun _ => 0) →
      f (fun i => g (v i) n) m = g (fun j => f (fun i => v i j) m) n from
    aux rows.entries x fun i h => False.elim (h (rows.covers i))
  intro l
  induction l with
  | nil =>
    intro v hv
    have z : v = fun _ _ => 0 := funext (fun i => hv i (by simp))
    rw [z]
    simp only [hg.zero, hf.zero]
  | cons a l ih =>
    intro v hv
    let y := fun i : I => if i = a then (fun _ : J => (0:K)) else v i
    have zy : ∀ i, i ∉ l → y i = fun _ => 0 := by
      intro i hi
      unfold y
      split
      · rfl
      · rename_i ne
        exact hv i (by simp [ne,hi])
    have induct := ih y zy
    let e : I → K := fun i => if i = a then 1 else 0
    have row : (fun i => g (v i) n) =
        plus (scale (g (v a) n) e) (fun i => g (y i) n) := by
      funext i
      by_cases eq : i = a
      · subst i
        simp [e, y, plus, scale, hg.zero, Semiring.mul_one, AddCommMonoid.add_zero]
      · simp [e, y, eq, plus, scale, Semiring.mul_zero, AddCommMonoid.zero_add]
    have col (j : J) : (fun i => v i j) = plus (scale (v a j) e) (fun i => y i j) := by
      funext i
      by_cases eq : i = a
      · subst i
        simp [e, y, plus, scale, Semiring.mul_one, AddCommMonoid.add_zero]
      · simp [e, y, eq, plus, scale, Semiring.mul_zero, AddCommMonoid.zero_add]
    have rcol : (fun j => f (fun i => v i j) m) =
        plus (scale (f e m) (v a)) (fun j => f (fun i => y i j) m) := by
      funext j
      rw [col j, hf.add, hf.mul]
      simp only [plus, scale]
      grind
    rw [row, rcol, hf.add, hf.mul, hg.add, hg.mul]
    simp only [plus, scale]
    grind

theorem kron_comp (hf : Linear f) (hs : Linear s) (rows : Schedule I) :
    kron r s ∘ kron f g = kron (r ∘ f) (s ∘ g) := by
  funext x z
  unfold kron
  simp only [Function.comp_apply]
  apply congrArg (fun v => r v z.1)
  funext m
  exact (commute_rows hf hs rows m z.2 (fun i => g (fun j => x (i,j)))).symm

theorem kron_scale (hf : Linear f) (a b : K) (g : Vec K J → Vec K N) :
    kron (scale a ∘ f) (scale b ∘ g) = scale (a*b) ∘ kron f g := by
  funext x z
  have h := congrFun (hf.mul b (fun i => g (fun j => x (i,j)) z.2)) z.1
  unfold scale at h
  simp only [kron, Function.comp_apply, scale]
  grind

end Products

structure Factor (K : Type u) [CommRing K] where
  idx : Type
  rows : Schedule idx
  A : Iso K idx

/-- Each factor has an independent copy digit. The width before padding
is h, and becomes h+1 during the implementation. -/
def cells (h : Nat) : List (Factor K) → Type
  | [] => Unit
  | a :: l => (Fin h × a.idx) × cells h l

abbrev Axis (K : Type u) [CommRing K] (h k : Nat) := (a : Factor K) →
  Vec K (Fin h × a.idx) → Vec K (Fin k × a.idx)

variable {h k m : Nat}

def axes (f : Axis K h k) :
    (l : List (Factor K)) → Vec K (cells h l) → Vec K (cells k l)
  | [] => id
  | a :: l => kron (f a) (axes f l)

theorem axes_linear (f : Axis K h k) (hf : ∀ a, Linear (f a)) (l : List (Factor K)) :
    Linear (axes f l) := by
  induction l with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | cons a l ih => exact kron_linear (hf a) ih

theorem axes_comp (g : Axis K k m) (f : Axis K h k)
    (hg : ∀ a, Linear (g a)) (hf : ∀ a, Linear (f a)) (l : List (Factor K)) :
    axes g l ∘ axes f l = axes (h := h) (k := m) (fun a => g a ∘ f a) l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [axes, cells]
    rw [kron_comp (hf a) (axes_linear g hg l) ((Schedule.fin h).pair a.rows), ih]

theorem axes_scale (f : Axis K h k) (hf : ∀ a, Linear (f a))
    (r : K) (l : List (Factor K)) :
    axes (h := h) (k := k) (fun a => scale r ∘ f a) l =
      scale (r ^ l.length) ∘ axes f l := by
  induction l with
  | nil =>
    funext x z
    change x z = r^0 * x z
    rw [Semiring.pow_zero, Semiring.one_mul]
  | cons a l ih =>
    simp only [axes, cells, ih, List.length_cons, Semiring.pow_succ]
    rw [kron_scale (hf a), CommSemiring.mul_comm r]

def swapAxis (h p : Nat) : Axis K (h+1) (h+1) := fun _ => swap p
def upperAxis (h p : Nat) (r : K) : Axis K (h+1) (h+1) :=
  fun a => scale r ∘ upper a.A p
def lowerAxis (h p : Nat) (r : K) : Axis K (h+1) (h+1) :=
  fun a => scale r ∘ lower a.A p

def round (h p : Nat) (r : K) (l : List (Factor K)) : Op K (cells (h+1) l) :=
  axes (upperAxis h p r) l ∘
    axes (lowerAxis h p r) l ∘ axes (upperAxis h p r) l ∘ axes (swapAxis h p) l

def layers (h : Nat) (r : K) (l : List (Factor K)) : Op K (cells (h+1) l) :=
  round h 1 r l ∘ round h 0 r l

theorem round_eq (h p : Nat) (r : K) (l : List (Factor K)) :
    round h p r l = axes (h := h+1) (k := h+1)
      (fun a => clearedMatching a.A p r) l := by
  have hu : ∀ a, Linear (upperAxis h p r a) := fun a =>
    (scale_linear r).comp (upper_linear a.A p)
  have hl : ∀ a, Linear (lowerAxis h p r a) := fun a =>
    (scale_linear r).comp (lower_linear a.A p)
  have hs : ∀ a, Linear (swapAxis (K := K) h p a) := fun _ => swap_linear p
  unfold round
  rw [axes_comp _ _ hu hs,
    axes_comp _ _ hl (fun a => (hu a).comp (hs a)),
    axes_comp _ _ hu (fun a => (hl a).comp ((hu a).comp (hs a)))]
  rfl

theorem cleared_linear (A : Iso K I) (h p : Nat) (r : K) :
    Linear (clearedMatching (h := h) A p r) :=
  (scale_linear r).comp ((upper_linear A p).comp
    ((scale_linear r).comp ((lower_linear A p).comp
      ((scale_linear r).comp ((upper_linear A p).comp (swap_linear p))))))

theorem layers_eq (h : Nat) (r : K) (l : List (Factor K)) :
    layers h r l = axes (h := h+1) (k := h+1) (fun a => cleared a.A h r) l := by
  rw [layers, round_eq, round_eq,
    axes_comp _ _ (fun a => cleared_linear a.A h 1 r)
      (fun a => cleared_linear a.A h 0 r)]
  rfl

def padding (h : Nat) : Axis K h (h+1) := fun _ => pad

def active (h : Nat) : Axis K h h := fun a => repeatMap a.A.f

/-- The six cleared shear stages contribute the scalar r^(6d) for d
factors. The input and output are embedded by the same zero padding. -/
theorem tensor_cleared (h : Nat) (r : K) (l : List (Factor K)) :
    layers h r l ∘ axes (padding h) l =
      scale ((r^6)^l.length) ∘ (axes (padding h) l ∘ axes (active h) l) := by
  have hp : ∀ a, Linear (padding (K := K) h a) := fun _ => pad_linear
  have hr : ∀ a, Linear (active (K := K) h a) := fun a => repeat_linear a.A.lf
  have hc : ∀ a : Factor K, Linear (cleared a.A h r) := fun a =>
    (cleared_linear a.A h 1 r).comp (cleared_linear a.A h 0 r)
  rw [layers_eq, axes_comp _ _ hc hp, axes_comp _ _ hp hr,
    ← axes_scale _ (fun a => (hp a).comp (hr a)) (r^6)]
  apply congrArg (fun f : Axis K h (h+1) => axes f l)
  funext a v
  exact cleared_factor a.A v r

/-- The unscaled case gives d-digit copies of the requested map,
including the zero values at every spare coordinate. -/
theorem tensor_factor (h : Nat) (l : List (Factor K)) (v : Vec K (cells h l)) :
    layers h 1 l (axes (padding h) l v) = axes (padding h) l (axes (active h) l v) := by
  have eq := congrFun (tensor_cleared h 1 l) v
  have one : ∀ n : Nat, (1 : K)^n = 1 := by
    intro n
    induction n with
    | zero => exact Semiring.pow_zero _
    | succ n ih => rw [Semiring.pow_succ, ih, Semiring.one_mul]
  funext z
  simpa only [Function.comp_apply, one, scale, Semiring.one_mul] using congrFun eq z

/-- Addresses index independent copies, with one digit per factor.
The coordinates of a single copy are indexed by the product of the
factor spaces. The physical layout interleaves these two tuples. -/
def addresses (h : Nat) : Nat → Type
  | 0 => Unit
  | d+1 => Fin h × addresses h d

def coords : List (Factor K) → Type
  | [] => Unit
  | a :: l => a.idx × coords l

def digits : List (Factor K) → Nat
  | [] => 0
  | _ :: l => digits l + 1

theorem digits_eq (l : List (Factor K)) : digits l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [digits, ih, List.length_cons]

def position (h : Nat) :
    (l : List (Factor K)) → addresses h (digits l) → coords l → cells h l
  | [], _, _ => ()
  | _ :: l, j, z => ((j.1,z.1), position h l j.2 z.2)

def unpack (h : Nat) :
    (l : List (Factor K)) → cells h l → addresses h (digits l) × coords l
  | [], _ => ((),())
  | _ :: l, z =>
    let t := unpack h l z.2
    ((z.1.1,t.1),(z.1.2,t.2))

theorem unpack_position (l : List (Factor K)) (j : addresses h (digits l)) (z : coords l) :
    unpack h l (position h l j z) = (j,z) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [unpack, position, ih]
    rfl

theorem position_unpack (l : List (Factor K)) (z : cells h l) :
    position h l (unpack h l z).1 (unpack h l z).2 = z := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [unpack, position, ih]
    rfl

def tensor : (l : List (Factor K)) → Op K (coords l)
  | [] => id
  | a :: l => kron a.A.f (tensor l)

def readCopy (h : Nat) (l : List (Factor K)) (j : addresses h (digits l))
    (v : Vec K (cells h l)) : Vec K (coords l) := v ∘ position h l j

theorem active_copy (l : List (Factor K)) (j : addresses h (digits l)) (v : Vec K (cells h l)) :
    readCopy h l j (axes (active h) l v) = tensor l (readCopy h l j v) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    funext z
    change a.A.f (fun r => axes (active h) l (fun y => v ((j.1,r),y))
        (position h l j.2 z.2)) z.1 =
      a.A.f (fun r => tensor l (fun y => v ((j.1,r),position h l j.2 y)) z.2) z.1
    apply congrArg (fun x => a.A.f x z.1)
    funext r
    exact congrFun (ih j.2 (fun y => v ((j.1,r),y))) z.2

/-- Widen the digit alphabet at every position. -/
def widen (h : Nat) : (d : Nat) → addresses h d → addresses (h+1) d
  | 0, _ => ()
  | d+1, j => (j.1.castSucc, widen h d j.2)

theorem padding_copy (l : List (Factor K)) (j : addresses h (digits l)) (v : Vec K (cells h l)) :
    readCopy (h+1) l (widen h (digits l) j) (axes (padding h) l v) = readCopy h l j v := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    funext z
    change pad (fun i : Fin h × a.idx =>
        axes (padding h) l (fun y => v (i,y)) (position (h+1) l (widen h (digits l) j.2) z.2))
        (j.1.castSucc,z.1) = v ((j.1,z.1),position h l j.2 z.2)
    simp only [pad, Fin.val_castSucc, j.1.isLt, dite_true]
    exact congrFun (ih j.2 (fun y => v ((j.1,z.1),y))) z.2

def spare (h : Nat) : (d : Nat) → addresses (h+1) d → Prop
  | 0, _ => False
  | d+1, j => j.1.val = h ∨ spare h d j.2

theorem spare_zero (l : List (Factor K)) (j : addresses (h+1) (digits l))
    (hj : spare h (digits l) j) (v : Vec K (cells h l)) :
    readCopy (h+1) l j (axes (padding h) l v) = (fun _ => 0) := by
  induction l with
  | nil => exact False.elim hj
  | cons a l ih =>
    funext z
    change pad (fun i : Fin h × a.idx =>
        axes (padding h) l (fun y => v (i,y)) (position (h+1) l j.2 z.2))
        (j.1,z.1) = 0
    simp only [pad]
    split
    · rename_i live
      exact congrFun (ih j.2 (hj.resolve_left (Nat.ne_of_lt live))
        (fun y => v ((⟨j.1.val,live⟩,z.1),y))) z.2
    · rfl

/-- End-to-end result for an arbitrary array of h^d independent inputs.
After six tensor shears and two signed tensor swaps each copy contains
its own tensor product, and every spare tuple has returned to zero. -/
theorem independent_copies (l : List (Factor K)) (v : Vec K (cells h l)) :
    let y := layers h 1 l (axes (padding h) l v)
    (∀ j, readCopy (h+1) l (widen h (digits l) j) y = tensor l (readCopy h l j v)) ∧
    (∀ j, spare h (digits l) j → readCopy (h+1) l j y = (fun _ => 0)) := by
  dsimp only
  rw [tensor_factor]
  exact ⟨fun j => (padding_copy l j _).trans (active_copy l j v),
    fun j hj => spare_zero l j hj _⟩

end ThinMatmul.SpareCopies
