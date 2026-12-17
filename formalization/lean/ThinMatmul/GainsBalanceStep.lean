import ThinMatmul.GainsGreedy

/-!
The two telescoping errors of Lemma E.1. The raw sums are g and b,
and v is the law before the next choice. The mixed-coordinate
correction has a potential whose increments leave only cubic error.
-/
namespace ThinMatmul.Gains
open Lean.Grind OrderedRing
universe v
variable {I : Type} [DecidableEq I]
variable {K : Type v} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
variable {axes : List I} {z : I → K} {t : K}

structure State (I : Type) (K : Type v) where
  v : I → K
  d : I → K
  g : I → K
  b : I → I → K

def initial (z : I → K) : State I K :=
  ⟨z,fun _ => 0,fun _ => 0,fun _ _ => 0⟩

def next (L : Log K) (z : I → K) (X : State I K) (t : K) (i : I) : State I K :=
  ⟨fun j => update t (bit K i j) (X.v j), discrepancy z X.d i t,
   fun j => X.g j + step L t * bit K i j,
   fun j k => X.b j k + t*(bit K i j*X.v k + bit K i k*X.v j)⟩

def potential (z : I → K) (X : State I K) (j k : I) :=
  2*z j * drift (z k) (X.d k) (X.v k) + 2*z k * drift (z j) (X.d j) (X.v j) +
    X.v j * X.v k-z j*z k

def residual (z : I → K) (X : State I K) (s : K) (j k : I) :=
  X.b j k - 2*z j*z k*s - potential z X j k

def average (X : State I K) (t : K) (i j : I) := mid t (bit K i j) (X.v j)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem exclusive (i : I) {j k : I} (h : j ≠ k) : bit K i j * bit K i k = 0 := by
  unfold bit
  split <;> split <;> grind

theorem cross_mid (ht : 0 < t) (ht' : 2*t ≤ 1) (a b x y : K) (h : a*b = 0) :
    t*(a*y+b*x) = 2*W t*mid t a x*mid t b y + update t a x * update t b y - x*y := by
  have e := (W_spec ht ht').1
  have h₁ := mid_update ht ht' a x
  have h₂ := mid_update ht ht' b y
  have h₃ : t*(a*y+b*x) = W t*(a*mid t b y+b*mid t a x) := by
    unfold mid update
    grind
  have h₄ : update t a x * update t b y - x*y =
      (update t a x-x)*mid t b y + (update t b y-y)*mid t a x := by
    unfold mid
    grind
  rw [h₁,h₂] at h₄
  grind

theorem drift_step (L : Log K) (z : I → K) (X : State I K) (ht : 0 < t) (ht' : 2*t ≤ 1)
    (i j : I) :
    drift (z j) ((next L z X t i).d j) ((next L z X t i).v j) =
    drift (z j) (X.d j) (X.v j) + W t*(average X t i j-z j) := by
  have h := mid_update ht ht' (bit K i j) (X.v j)
  simp only [drift,next,discrepancy,average]
  grind

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem linear_step (L : Log K) (z : I → K) (X : State I K) (s t : K) (i j : I) :
    (next L z X t i).g j-z j*(step L t+s)-(next L z X t i).d j =
      (X.g j-z j*s-X.d j) + (step L t-W t)*(bit K i j-z j) := by
  simp only [next,discrepancy]
  grind

theorem residual_step (L : Log K) (z : I → K) (X : State I K) (s : K)
    (ht : 0 < t) (ht' : 2*t ≤ 1) (i : I) {j k : I} (ne : j ≠ k) :
    residual z (next L z X t i) (step L t+s) j k =
      residual z X s j k + (2*W t*(average X t i j-z j)*(average X t i k-z k) -
        2*z j*z k*(step L t-W t)) := by
  have e := cross_mid ht ht' _ _ (X.v j) (X.v k) (exclusive (K:=K) i ne)
  unfold residual potential
  rw [drift_step L z X ht ht', drift_step L z X ht ht']
  simp only [next,average]
  rw [e]
  grind

theorem linear_cost (L : Log K) (law : Law axes z) (ht : 0 < t) (ht' : 2*t ≤ 1)
    (hf : Fine t) (i j : I) :
    Within (4*t^3) ((step L t-W t)*(bit K i j-z j)) := by
  have hz := law.unit j
  have hi := bit_bounds (K:=K) i j
  have h : Within 1 (bit K i j-z j) := by unfold Within; grind
  have e := (midpoint_error L ht ht' hf).mul h
  rw [Semiring.mul_one] at e
  exact e

omit [DecidableEq I] in
theorem cross_cost (L : Log K) (law : Law axes z) (ht : 0 < t) (ht' : 2*t ≤ 1)
    (hf : Fine t) (j k : I) {x y : K} (hx : Within (16*t) x) (hy : Within (16*t) y) :
    Within (1032*t^3) (2*W t*x*y - 2*z j*z k*(step L t-W t)) := by
  obtain ⟨_,hw,hw'⟩ := W_spec ht ht'
  have w := (within_self (show 0 ≤ W t by grind)).mono hw'
  have a := (((within_self (show (0:K) ≤ 2 by grind)).mul w).mul hx).mul hy
  have j₀ := within_one (law.unit j).1 (law.unit j).2
  have k₀ := within_one (law.unit k).1 (law.unit k).2
  have b := (((within_self (show (0:K) ≤ 2 by grind)).mul j₀).mul k₀).mul
    (midpoint_error L ht ht' hf)
  have e := a.sub b
  rwa [show 2*(2*t)*(16*t)*(16*t) + 2*1*1*(4*t^3) = 1032*t^3 by grind] at e

end ThinMatmul.Gains
