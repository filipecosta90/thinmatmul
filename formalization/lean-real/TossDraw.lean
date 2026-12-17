import Toss
import BoundaryPair
import OcStart

/-! Draw the target followed by the two reset flags. The result records
the two credits in bits and the occupation before the first reset. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
namespace ThinMatmul.Border.Tail.Toss
open Real
noncomputable section
open Occupancy (duration occupy)
open Gains (A B)
variable {ρ t a x y : ℝ} {ts : List ℝ}

structure Legal (ρ t : ℝ) : Prop where
  lo : 0≤ρ
  hi : ρ≤1
  pos : 0<t
  cap : 2*t≤1

def mix (a : ℝ) (F : Bool → ℝ) := (1-a)*F false+a*F true

abbrev Draw := Bool × Bool × Bool

def toss (ρ t : ℝ) (F : Draw → ℝ) :=
  mix (1-ρ) fun j => mix (A t (1/2)) fun p => mix (B t (1/2)) fun q => F (j,p,q)

def mid (b : Mark) (d : Draw) := if d.2.1 then none else b
def after (b : Mark) (d : Draw) := if d.2.2 then some d.1 else mid b d
def flag (b : Mark) : ℝ := if b.isSome then 1 else 0

structure Data where
  z : ℝ
  x : ℝ
  u : ℝ

def gain (t : ℝ) (b : Mark) (d : Draw) : Data :=
  ⟨reward d.1 t (some false) (mid b d) / Real.log 2,
   reward d.1 t none (mid b d) / Real.log 2, flag b * duration t⟩

def Data.plus (p q : Data) : Data := ⟨p.z+q.z,p.x+q.x,p.u+q.u⟩

def play (ρ : ℝ) : List ℝ → Mark → (Data → ℝ) → ℝ
  | [],_,F => F ⟨0,0,0⟩
  | t::ts,b,F => toss ρ t fun d =>
    play ρ ts (after b d) (fun x => F ((gain t b d).plus x))

variable {F G : Draw → ℝ} {b : Mark}

theorem mix_mono {F G : Bool → ℝ} (h : 0≤a) (g : a≤1) (u : ∀ i, F i ≤ G i) :
    mix a F ≤ mix a G :=
  add_le_add (mul_le_mul_of_nonneg_left (u _) (by linarith)) (mul_le_mul_of_nonneg_left (u _) h)

theorem Legal.mono (v : Legal ρ t) (u : ∀ d, F d ≤ G d) :
    toss ρ t F ≤ toss ρ t G := by
  obtain ⟨l,h,p,q⟩ := v
  obtain ⟨r,s,w,x⟩ := Gains.tilted p q (by norm_num : (0:ℝ)<1/2) (by norm_num)
  refine mix_mono (by linarith) (by linarith) fun j => ?_
  exact mix_mono r.le s.le fun i => mix_mono w.le x.le fun k => u (j,i,k)

theorem toss_const (ρ t x : ℝ) : toss ρ t (fun _ => x) = x := by
  simp only [toss,mix]
  ring

theorem toss_add (ρ t : ℝ) (F G : Draw → ℝ) :
    toss ρ t (fun d => F d + G d) = toss ρ t F + toss ρ t G := by
  simp only [toss,mix]
  ring

theorem toss_scale (ρ t a : ℝ) (F : Draw → ℝ) :
    toss ρ t (fun d => a*F d) = a*toss ρ t F := by
  simp only [toss,mix]
  ring

theorem play_add (ρ : ℝ) (ts : List ℝ) (b : Mark) (F G : Data → ℝ) :
    play ρ ts b (fun d => F d + G d) = play ρ ts b F + play ρ ts b G := by
  induction ts generalizing b F G with
  | nil => rfl
  | cons t ts ih =>
    rw [play,play,play,← toss_add]
    congr 1
    funext d
    exact ih _ _ _

theorem play_scale (ρ : ℝ) (ts : List ℝ) (b : Mark) (a : ℝ) (F : Data → ℝ) :
    play ρ ts b (fun d => a * F d) = a * play ρ ts b F := by
  induction ts generalizing b F with
  | nil => rfl
  | cons t ts ih =>
    rw [play,play,← toss_scale]
    congr 1
    funext d
    exact ih _ _

theorem play_mono (h : ∀ t ∈ ts, Legal ρ t) (b : Mark) {F G : Data → ℝ}
    (u : ∀ i, F i ≤ G i) : play ρ ts b F ≤ play ρ ts b G := by
  induction ts generalizing b F G with
  | nil => exact u _
  | cons t ts ih =>
    rw [List.forall_mem_cons] at h
    exact h.1.mono fun _ => ih h.2 _ fun _ => u _

end
end ThinMatmul.Border.Tail.Toss
