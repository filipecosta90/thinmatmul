import TossDraw

/-! Average first over the fixed target lists. At least one list is as
good as this average. The two remaining tosses are the original run. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
namespace ThinMatmul.Border.Tail.Toss
open Real
noncomputable section
open Occupancy (duration occupy)
open Gains (A B)
variable {ρ t a x y : ℝ} {ts : List ℝ}


def targets (ρ : ℝ) : List ℝ → (Jobs → ℝ) → ℝ
  | [],F => F []
  | t::ts,F => mix (1-ρ) fun j => targets ρ ts (fun a => F (a++[(t,j)]))

theorem targets_mix (ρ : ℝ) (ts : List ℝ) (p : ℝ) (F : Bool → Jobs → ℝ) :
    targets ρ ts (fun l => mix p (fun j => F j l)) =
      mix p fun j => targets ρ ts (F j) := by
  induction ts generalizing F with
  | nil => rfl
  | cons t ts ih =>
    simp only [targets]
    have h (q : Bool) := ih (fun b l => F b (l++[(t,q)]))
    conv_lhs => arg 2; ext i; rw [h i]
    simp only [mix]
    ring

theorem pick (lo : 0≤ρ) (hi : ρ≤1) (ts : List ℝ) (F : Jobs → ℝ) :
    ∃ a : Jobs, a.map Prod.fst = ts.reverse ∧ targets ρ ts F ≤ F a := by
  induction ts generalizing F with
  | nil => exact ⟨[],rfl,le_rfl⟩
  | cons t ts ih =>
    let g := fun j : Bool => targets ρ ts (fun a => F (a++[(t,j)]))
    have best : ∃ j, mix (1-ρ) g ≤ g j := by
      unfold mix
      rcases le_total (g false) (g true) with h|h
      · exact ⟨true,by nlinarith⟩
      exact ⟨false,by nlinarith⟩
    obtain ⟨j,h⟩ := best
    obtain ⟨a,eq,q⟩ := ih (fun a => F (a++[(t,j)]))
    exact ⟨a++[(t,j)],by simp [eq], h.trans q⟩

def evaluate (l : List Move) (b : Mark) (w : List Bool) (i : Mark) :=
  score i l b w / Real.log 2

theorem moves_end (a : Jobs) (t : ℝ) (j : Bool) :
    moves (a++[(t,j)]) = first t :: last j t :: moves a := by
  induction a with
  | nil => rfl
  | cons ti a ih =>
    rcases ti with ⟨s,i⟩
    simp only [List.cons_append,moves,ih]

abbrev times (n : ℕ) := (Dyadic.times ℝ (wide n)).reverse

end
end ThinMatmul.Border.Tail.Toss
