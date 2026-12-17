import BorderPrefix
/-! Numerical groups are built backwards from their common terminal
box. The choice of entering output affects only the branch law. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ThinMatmul.Border.Dyad
open Real
variable {s r : ℕ} {v u : Box}

def bump (v : Box) (y : Fin 3) (h : ℕ) : Box :=
  fun i => v i + if i = y then h else 0

def dim (v : Box) := v 0 + v 1 + v 2 - 1

theorem dim_bump (pos : ∀ i, 0 < v i) (y : Fin 3) (h : ℕ) :
    dim (bump v y h) = dim v + h := by
  have := pos 0
  rcases (show y = 0 ∨ y = 1 ∨ y = 2 by omega) with rfl|rfl|rfl <;>
    simp [dim,bump] <;> omega

structure Track (s : ℕ) where
  v : ℕ → Box
  y : ℕ → Fin 3
  h : ℕ → ℕ
  p : ℕ → ℕ
  prob : ℕ → ℝ
  out : Fin 3 → List Bool → Fin 3
  begin : ∀ i, out i [] = i
  valid : ∀ d, 0 ≤ prob d ∧ prob d ≤ 1
  pos : ∀ d ≤ s, ∀ i, 0 < v d i
  drop : ∀ d < s, v d = bump (v (d+1)) (y d) (h d)
  width : ∀ d < s, 2 ≤ p d
  div : ∀ d < s, (p d+1)*h d + 1 = v d 0 + v d 1 + v d 2
  next : ∀ i (w : List Bool), w.length < s → ∀ b : Bool,
    out i (w++[b]) = if b then y w.length else out i w

namespace Track
variable (a : Track s)

def run (i : Fin 3) : Series s where
  sizes := a.v
  target := a.y
  stride := a.h
  p := a.p
  output := a.out i
  chance w := 1-a.prob w.length
  valid w := by have e := a.valid w.length;constructor <;> linarith
  pos := a.pos
  drop d h j := congrFun (a.drop d h) j
  width := a.width
  div := a.div
  next := a.next i

def blank (u : Box) (pos : ∀ i, 0 < u i) : Track 0 :=
  ⟨fun _ => u,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun i _ => i,fun _ => rfl,
    fun _ => ⟨le_rfl,zero_le_one⟩,fun _ _ => pos,by simp,by simp,by simp,by simp⟩

structure Push (a : Track s) where
  y : Fin 3
  t : ℝ
  p : ℕ
  h : ℕ
  law : 0 ≤ t ∧ t ≤ 1
  large : 2 ≤ p
  ok : p*h = dim (a.v 0)

def load (d : a.Push) : Track (s+1) where
  v := fun k => Nat.casesOn k (bump (a.v 0) d.y d.h) a.v
  y := fun k => Nat.casesOn k d.y a.y
  h := fun k => Nat.casesOn k d.h a.h
  p := fun k => Nat.casesOn k d.p a.p
  prob := fun k => Nat.casesOn k d.t a.prob
  out i l := match l with
    | [] => i
    | b::w => a.out (if b then d.y else i) w
  begin _ := rfl
  valid k := by
    cases k with
    | zero => exact d.law
    | succ k => exact a.valid k
  pos k h := by
    cases k with
    | zero => exact fun i => (a.pos 0 (by omega) i).trans_le (Nat.le_add_right ..)
    | succ k => exact a.pos k (by omega)
  drop k h := by
    cases k with
    | zero => rfl
    | succ k => exact a.drop k (by omega)
  width k h := by
    cases k with
    | zero => exact d.large
    | succ k => exact a.width k (by omega)
  div k h := by
    cases k with
    | zero =>
      let z := bump (a.v 0) d.y d.h
      have x : 0 < z 0 := (a.pos 0 (by omega) 0).trans_le (Nat.le_add_right ..)
      have id : dim z = d.p*d.h+d.h := (dim_bump (a.pos 0 (by omega)) _ _).trans
        (congrArg (·+d.h) d.ok.symm)
      unfold dim at id
      change (d.p+1)*d.h+1=z 0+z 1+z 2
      rw [Nat.add_mul,one_mul]
      omega
    | succ k => exact a.div k (by omega)
  next i w h b := by
    cases w with
    | nil => exact a.begin (if b then d.y else i)
    | cons b' w => exact a.next (if b' then d.y else i) w (Nat.lt_of_succ_lt_succ h) b

private theorem active (S : Series s) (w : List Bool) (h : w.length < s) (e : S.target w.length ≠ S.output w) :
    (S.policy ℚ).task w = some (S.move w h e) := by simp [Series.policy,h,e]

private theorem idle (S : Series s) (w : List Bool) (h : w.length < s) (e : S.target w.length = S.output w) :
    (S.policy ℚ).task w = none := by simp [Series.policy,h,e]

theorem child (d : a.Push) (x : Fin 3) (b : Bool) :
    (((a.load d).run x).policy ℚ).child b =
      (a.run (if b then d.y else x)).policy ℚ := by
  let z := if b then d.y else x
  have eq : (((a.load d).run x).policy ℚ).child b =
      { (a.run z).policy ℚ with task := ((((a.load d).run x).policy ℚ).child b).task } := by
    rfl
  rw [eq]
  refine congrArg (fun t => { (a.run z).policy ℚ with task := t }) (show ((((a.load d).run x).policy ℚ).child b).task = ((a.run z).policy ℚ).task from ?_)
  funext w
  change (((a.load d).run x).policy ℚ).task (b::w) = ((a.run z).policy ℚ).task w
  by_cases h : w.length < s
  · have hs : (b::w).length < s+1 := by simp [h]
    by_cases f : a.y w.length = a.out z w
    · exact (idle ((a.load d).run x) (b::w) hs f).trans (idle (a.run z) w h f).symm
    exact (active ((a.load d).run x) (b::w) hs f).trans
      (active (a.run z) w h f).symm
  have hs : ¬ (b::w).length < s+1 := by simp [h]
  simp only [Series.policy,dite_eq_right h,dite_eq_right hs]
end Track
end ThinMatmul.Border.Dyad
