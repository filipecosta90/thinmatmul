import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Conditional interval splits. A label is false on the left and true on
the right. An unchanged node can use left probability one. -/
set_option autoImplicit false
namespace ThinMatmul.Border

structure Node where
  held : Fin 3
  left : ℝ
  lo : 0 ≤ left
  hi : left ≤ 1

abbrev Tree := List Bool → Node
abbrev Box := Fin 3 → ℕ

namespace Node
variable (a : Node) (H : Box)

noncomputable def cut := ⌊(H a.held:ℝ) * a.left⌋₊

theorem fits : a.cut H ≤ H a.held := by
  apply Nat.floor_le_of_le
  exact mul_le_of_le_one_right (by positivity) a.hi

noncomputable def size (b : Bool) (i : Fin 3) :=
  if i = a.held then if b then H i - a.cut H else a.cut H else H i

noncomputable def offset (b : Bool) (i : Fin 3) :=
  if i = a.held ∧ b = true then a.cut H else 0

noncomputable def chance (b : Bool) (i : Fin 3) :=
  if i = a.held then if b then 1-a.left else a.left else 1

theorem valid (b : Bool) (i : Fin 3) : 0 ≤ a.chance b i ∧ a.chance b i ≤ 1 := by
  have := a.hi
  have := a.lo
  unfold chance
  split
  · split <;> constructor <;> linarith [a.hi,a.lo]
  exact ⟨zero_le_one,le_rfl⟩

theorem close (b : Bool) (i : Fin 3) :
    |(a.size H b i:ℝ) - H i * a.chance b i| ≤ 1 := by
  have h : (a.cut H:ℝ) ≤ H a.held * a.left :=
    Nat.floor_le (mul_nonneg (by positivity) a.lo)
  have k : (H a.held:ℝ) * a.left < a.cut H + 1 := Nat.lt_floor_add_one _
  by_cases e : i = a.held
  · subst i
    cases b <;> simp only [size,chance,ite_true,Bool.false_eq_true,ite_false,
      Nat.cast_sub (a.fits H)] <;> rw [abs_le] <;> constructor <;> linarith
  simp [size,chance,e]

theorem upper (b : Bool) (i : Fin 3) : a.offset H b i + a.size H b i ≤ H i := by
  have := a.fits H
  by_cases e : i = a.held <;> cases b <;> simp [size,offset,e] <;> omega

theorem sides (i : Fin 3) (b : Bool) (x : ℕ) :
    a.offset H b i ≤ x ∧ x < a.offset H b i + a.size H b i ↔
      x < H i ∧ (i = a.held → (b = true ↔ a.cut H ≤ x)) := by
  have := a.fits H
  by_cases e : i = a.held <;> cases b <;> simp [offset,size,e] <;> omega
end Node

namespace Tree
variable (t : Tree) (H : Box)

def child (b : Bool) : Tree := fun w => t (b :: w)

noncomputable def mass (t : Tree) (i : Fin 3) : List Bool → ℝ
  | [] => 1
  | b :: w => (t []).chance b i * mass (t.child b) i w

noncomputable def count (t : Tree) (H : Box) : List Bool → Box
  | [] => H
  | b :: w => count (t.child b) ((t []).size H b) w

noncomputable def start (t : Tree) (H : Box) : List Bool → Box
  | [] => fun _ => 0
  | b :: w => fun i =>
    (t []).offset H b i + start (t.child b) ((t []).size H b) w i

theorem unit (i : Fin 3) (w : List Bool) : 0 ≤ t.mass i w ∧ t.mass i w ≤ 1 := by
  induction w generalizing t with
  | nil => exact ⟨zero_le_one,le_rfl⟩
  | cons b w ih =>
    obtain ⟨a,c⟩ := (t []).valid b i
    obtain ⟨d,e⟩ := ih (t.child b)
    exact ⟨mul_nonneg a d,(mul_le_of_le_one_left d c).trans e⟩

theorem error (w : List Bool) (i : Fin 3) :
    |(t.count H w i:ℝ) - H i * t.mass i w| ≤ w.length := by
  induction w generalizing t H with
  | nil => simp [count,mass]
  | cons b w ih =>
    let a := t []
    let v := t.child b
    let F := a.size H b
    have h := ih v F
    have u := v.unit i w
    have small : |((F i:ℝ) - H i * a.chance b i) * v.mass i w| ≤ 1 := by
      rw [abs_mul,abs_of_nonneg u.1]
      exact (mul_le_of_le_one_left u.1 (a.close H b i)).trans u.2
    rw [List.length_cons,Nat.cast_add,Nat.cast_one]
    exact le_trans (le_of_eq (congrArg abs (show
      (t.count H (b::w) i:ℝ) - H i * t.mass i (b::w) =
      ((v.count F w i:ℝ) - F i * v.mass i w) +
      ((F i:ℝ) - H i * a.chance b i) * v.mass i w by
      rw [count,mass]; change (v.count F w i:ℝ) - H i * (a.chance b i * v.mass i w) = _; ring)))
      ((abs_add_le ..).trans (add_le_add h small))

theorem contained (w : List Bool) (i : Fin 3) : t.start H w i + t.count H w i ≤ H i := by
  induction w generalizing t H with
  | nil => simp [start,count]
  | cons b w ih =>
    rw [start,count,add_assoc]
    exact (Nat.add_le_add_left (ih _ _) _).trans ((t []).upper H b i)

def inside (w : List Bool) (x : Box) : Prop :=
  ∀ i, t.start H w i ≤ x i ∧ x i < t.start H w i + t.count H w i

theorem Inside.bound {w : List Bool} {x : Box} (h : t.inside H w x) (i : Fin 3) : x i < H i :=
  (h i).2.trans_le (t.contained H w i)

theorem step (b : Bool) (w : List Bool) (x : Box) :
    t.inside H (b::w) x ↔
      (∀ i, x i < H i) ∧ (b = true ↔ (t []).cut H ≤ x (t []).held) ∧
      (t.child b).inside ((t []).size H b) w (fun i => x i - (t []).offset H b i) := by
  let a := t []
  let v := t.child b
  let F := a.size H b
  constructor
  · intro h
    refine ⟨Inside.bound t H h,?_,?_⟩
    · have e := h a.held
      rw [start,count] at e
      have bound := v.contained F w a.held
      apply ((a.sides H a.held b (x a.held)).mp ?_).2 rfl
      change a.offset H b a.held + v.start F w a.held ≤ _ ∧
        _ < a.offset H b a.held + v.start F w a.held + v.count F w a.held at e
      change _ ∧ _ < _ + F a.held
      omega
    · intro i
      have e := h i
      rw [start,count] at e
      dsimp only at e ⊢
      omega
  · rintro ⟨hx,hb,tail⟩ i
    have u := ((t []).sides H i b (x i)).mpr ⟨hx i,fun e => by rw [e]; exact hb⟩
    have p := tail i
    rw [start,count]
    dsimp only at p ⊢
    omega

theorem partition (s : ℕ) (x : Box) (hx : ∀ i, x i < H i) :
    ∃! w : List Bool, w.length = s ∧ t.inside H w x := by
  induction s generalizing t H x with
  | zero =>
    exact ⟨[],⟨rfl,fun i => by simpa [start,count] using hx i⟩,fun w h => List.length_eq_zero_iff.mp h.1⟩
  | succ s ih =>
    let a := t []
    let b := decide (a.cut H ≤ x a.held)
    have hb : b = true ↔ a.cut H ≤ x a.held := decide_eq_true_iff
    have lower (i) := (a.sides H i b (x i)).mpr ⟨hx i,fun e => by rw [e]; exact hb⟩
    have tail (i) : x i - a.offset H b i < a.size H b i := by
      have := lower i
      omega
    obtain ⟨w,⟨len,h⟩,unique⟩ := ih (t.child b) _ _ tail
    refine ⟨b::w,⟨by simp [len],(t.step H b w x).mpr ⟨hx,hb,h⟩⟩,?_⟩
    rintro (_|⟨c,u⟩) ⟨eq,incl⟩
    · simp at eq
    obtain ⟨_,hc,inside⟩ := (t.step H c u x).mp incl
    have cb : c = b := Bool.eq_iff_iff.mpr (hc.trans hb.symm)
    subst c
    rw [unique u ⟨Nat.succ.inj eq,inside⟩]
end Tree
end ThinMatmul.Border
