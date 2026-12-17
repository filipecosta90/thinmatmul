import TiltGains

/-! Work directly with the finite coin histories. A successful toss
on an inactive split records a redundant refresh of the same mark. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 5000
namespace ThinMatmul.Border.Tail
open Real
noncomputable section
abbrev Mark := Option Bool
variable {f x y t b m : ℝ}

structure Move where
  aim : Mark
  chance : ℝ → ℝ
  credit : Mark → Mark → ℝ

abbrev Test := List Bool → ℝ

def run (f : ℝ) : List Move → Test → ℝ
  | [],F => F []
  | a::l,F => (1-a.chance f)*run f l (fun w => F (false::w)) +
    a.chance f*run f l (fun w => F (true::w))

def score (i : Mark) : List Move → Mark → Test
  | [],_,_ => 0
  | _::_,_,[] => 0
  | a::l,z,c::w => a.credit i z + score i l (if c then a.aim else z) w

def mean (f : ℝ) (i : Mark) : List Move → Mark → ℝ
  | [],_ => 0
  | a::l,z => a.credit i z + (1-a.chance f)*mean f i l z + a.chance f*mean f i l a.aim

def mass (f : ℝ) (l : List Move) := (l.map fun a => a.chance f).sum

def Good (f : ℝ) (a : Move) :=
  0 < a.chance f ∧ a.chance f < 1 ∧
  ∀ i z, 0 ≤ a.credit i z ∧ a.credit i z ≤ 8*a.chance f

variable {l : List Move} {F G : Test}

theorem mono (ok : ∀ a ∈ l, Good f a) (h : ∀ w, F w ≤ G w) :
    run f l F ≤ run f l G := by
  induction l generalizing F G with
  | nil => exact h []
  | cons a l ih =>
    simp only [List.forall_mem_cons] at ok
    simp only [run]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih ok.2 (fun _ => h _)) (sub_nonneg.mpr ok.1.2.1.le))
      (mul_le_mul_of_nonneg_left (ih ok.2 (fun _ => h _)) ok.1.1.le)

theorem constant (f : ℝ) (l : List Move) (x : ℝ) : run f l (fun _ => x) = x := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [run,ih];ring

theorem plus (f : ℝ) (l : List Move) (F G : Test) :
    run f l (fun w => F w + G w) = run f l F + run f l G := by
  induction l generalizing F G with
  | nil => rfl
  | cons a l ih =>
    simp only [run]
    rw [ih (fun w => F (false::w)) (fun w => G (false::w)),
      ih (fun w => F (true::w)) (fun w => G (true::w))]
    ring

theorem scale (f : ℝ) (l : List Move) (v : ℝ) (F : Test) :
    run f l (fun w => v * F w) = v * run f l F := by
  induction l generalizing F with
  | nil => rfl
  | cons a l ih =>
    simp only [run]
    rw [ih (fun w => F (false::w)),ih (fun w => F (true::w))]
    ring

theorem spread (ok : ∀ a ∈ l, Good f a) (i z u : Mark) :
    |mean f i l z - mean f i l u| ≤ 8 := by
  induction l with
  | nil => simp [mean]
  | cons a l ih =>
    simp only [List.forall_mem_cons] at ok
    have h := abs_le.mp (ih ok.2)
    have le := sub_nonneg.mpr ok.1.2.1.le
    obtain ⟨p,q⟩ := ok.1.2.2 i z
    obtain ⟨r,s⟩ := ok.1.2.2 i u
    simp only [mean,abs_le]
    constructor <;> linarith [mul_le_mul_of_nonneg_left h.1 le,mul_le_mul_of_nonneg_left h.2 le]

end
end ThinMatmul.Border.Tail
