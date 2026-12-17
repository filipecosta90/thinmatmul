import TossDraw
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
namespace ThinMatmul.Border.Tail.Toss
open Real
noncomputable section
open Occupancy (duration occupy)
open Gains (A B)
variable {ρ t a x y : ℝ} {ts : List ℝ}

theorem Legal.pull (h : Legal ρ t) (b : Mark) (P : Mark → ℝ) :
    toss ρ t (fun d => P (after b d)) =
    (1-t)*P b + (t/2)*P none +
      (t/2)*(ρ*P (some false)+(1-ρ)*P (some true)) := by
  have den : 2-t ≠ 0 := by linarith [h.cap]
  simp only [toss,mix,after,mid,Bool.false_eq_true,ite_true,ite_false,A,B]
  field_simp
  ring

theorem occupied (h : ∀ t ∈ ts, Legal ρ t) (b : Mark) (P : ℝ → ℝ) :
    play ρ ts b (fun p => P p.u) = occupy ts b.isSome P := by
  induction ts generalizing b P with
  | nil => rfl
  | cons t ts ih =>
    rw [List.forall_mem_cons] at h
    let G := fun u => P ((if b.isSome then duration t else 0) + u)
    have eq : play ρ (t::ts) b (fun p => P p.u) =
        toss ρ t (fun d => occupy ts (after b d).isSome G) := by
      rw [play]
      congr 1
      funext d
      refine Eq.trans ?_ (ih h.2 _ G)
      unfold G
      simp only [Data.plus,gain,flag,ite_mul,one_mul,zero_mul]
    rw [eq,h.1.pull b (fun j => occupy ts j.isSome G),occupy]
    change _ = (1-t)*occupy ts b.isSome G + (t/2)*occupy ts false G + (t/2)*occupy ts true G
    simp only [Option.isSome_none,Option.isSome_some]
    ring

inductive Axis
  | side | width | residual
  deriving DecidableEq

def κ (ρ : ℝ) := 2*ρ*(1-ρ)

def value (ρ : ℝ) (m : Axis) (l : ℝ) (p : Data) :=
  let v := p.z - ρ*l
  let W := p.x + (2*ρ-1)*v
  match m with
  | .side => v
  | .width => W - ρ*(1-ρ)*l
  | .residual => W - κ ρ*p.u

theorem value_add (ρ : ℝ) (m : Axis) (l l' : ℝ) (p q : Data) :
    value ρ m (l+l') (p.plus q) = value ρ m l p + value ρ m l' q := by
  cases m <;> simp only [value,Data.plus] <;> ring

def f (ρ : ℝ) : Mark → ℝ
  | none => 0
  | some false => 1-ρ
  | some true => -ρ

def bias (ρ : ℝ) (b : Mark) : Axis → ℝ
  | .side => f ρ b
  | .width => κ ρ*(flag b-1/2)
  | .residual => 0

def loss (ρ : ℝ) (b : Mark) : Axis → ℝ
  | .side => bias ρ b .side
  | .width => κ ρ*flag b
  | .residual => κ ρ*flag b

/-- The credit table is averaged over both the tosses and the second target. -/
theorem expected (ρ t : ℝ) (b : Mark) (m : Axis) :
    toss ρ t (fun d => value ρ m (duration t) (gain t b d)) =
      duration t * (bias ρ b m - A t (1/2)*loss ρ b m) := by
  rcases b with _|(_|_) <;> cases m <;>
    simp [toss,mix,value,gain,reward,mid,loss,bias,f,κ,flag,duration] <;> ring

theorem Legal.renew (h : Legal ρ t) (b : Mark) (m : Axis) :
    toss ρ t (fun d => bias ρ (after b d) m) = (1-t)*bias ρ b m := by
  rw [h.pull b (fun j => bias ρ j m)]
  cases m <;> simp only [bias,κ,f,flag,Option.isSome_none,Option.isSome_some,
    Bool.false_eq_true,ite_false,ite_true] <;> ring

theorem kappa_range (lo : 0≤ρ) (hi : ρ≤1) : 0 ≤ κ ρ ∧ κ ρ ≤ 1 := by
  unfold κ
  constructor
  · exact mul_nonneg (by positivity) (by linarith)
  nlinarith [sq_nonneg (2*ρ-1)]

theorem bias_bound (lo : 0≤ρ) (hi : ρ≤1) (b : Mark) (m : Axis) :
    |bias ρ b m| ≤ 1 ∧ |loss ρ b m| ≤ 1 := by
  have k := kappa_range lo hi
  rcases b with _|(_|_) <;> cases m <;>
    simp only [loss,bias,f,flag,Option.isSome_none,Option.isSome_some,
      Bool.false_eq_true,ite_false,ite_true,abs_le] <;> repeat' first | constructor | linarith

end
end ThinMatmul.Border.Tail.Toss
