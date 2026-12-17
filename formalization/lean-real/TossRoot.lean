import TossTails
import FineSum

/-! One paired root. Jobs are stored in reverse order, while the tosses
are in execution order. Occupation is charged before either reset. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 6000
namespace ThinMatmul.Border.Tail.Toss.Root
open Real
open Occupancy (duration occupy)
open Gains (A B)
noncomputable section
variable {δ σ x t c C L : ℝ} {n k : ℕ} {ts : List ℝ} {a b : Jobs} {w : List Bool}

def before : Jobs → Mark → List Bool → ℝ
  | (t,j)::xs, v, p::q::w =>
      flag v * duration t + before xs (after v (j,p,q)) w
  | _,_,_ => 0

def occupation (a : Jobs) (w : List Bool) : ℝ := before a.reverse none w

structure Pass (n : ℕ) (σ c C L : ℝ) (a : Jobs) (w : List Bool) : Prop where
  sum : bits a w (some true) + bits a w (some false) = n
  near : |bits a w (some false) - σ*n| + |occupation a w - n/2| ≤ C*√(n*L)
  corrected : |bits a w none + (2*σ-1)*(bits a w (some false)-σ*n)
    - κ σ*occupation a w| ≤ C*L
  «prefix» : ∀ b d : Jobs, a=d++b → ∀ i : Mark,
    c*length (b.map Prod.fst) - C*L ≤ bits b w i

def slope (δ : ℝ) := δ^2 / 2
def factor (δ : ℝ) := 4194304 / δ^2

end
end ThinMatmul.Border.Tail.Toss.Root
