import RamCut

/-! Packed field multiplication through the supplied polynomial, including
the cost of reducing all generator products. The algebraic guarantee
is stronger than irreducibility requires. At every root of that polynomial
in a commutative ring the decoded product agrees with matrix multiplication. -/
namespace ThinMatmul.WordRAM
open PackedRam (width width_bounds lanes lane_bits blocks blocks_bounds blocks_min)
open Straight (Grid MM)
namespace Monic
variable {p r n s g h C a b c : ℕ}


open Real
variable {a₀ b₀ c₀ t z k L : ℕ}

def evaluates (hp : 2 ≤ p) (r d e f g : ℕ)
    (run : List ℕ → List ℕ → List ℕ → List ℕ) : Prop :=
  ∀ (Q : List ℕ), Q.length = r → (∀ i < r, lookup Q i < p) →
  ∀ (x : Grid d e → V p r) (y : Grid e f → V p r),
    ∃ w : Grid d f → V p r,
      run (table p r Q) (binary (digits hp r) g x) (binary (digits hp r) g y) =
        binary (digits hp r) g w ∧
      ∀ {K : Type} [CommRing K], ∀ (φ : ZMod p →+* K) (θ : K), Root φ θ Q r →
      ∀ i : Grid d f,
        value φ θ (w i) =
          ((List.finRange e).map fun j => value φ θ (x (i.1,j)) * value φ θ (y (j,i.2))).sum

def Runs (hp : 2 ≤ p) (r : ℕ) (F : Program) (C h a b c t d e f z k : ℕ) : Prop :=
  let g := lanes h (r*width p)
  F.Fits a b c ∧ ∀ W, capacity h C ≤ W → ∃ u : Chip (2*C),
    u.Small h ∧ z + F.elapsed u h g r a b c t + prepare r ≤ k ∧
    evaluates hp r d e f g (F.amplify u W h g r (r*width p) a b c t d e f)

def rateField (C L : ℕ) := L + (128*(C*C+C*C*C))*4

variable {F : Program} {d e f : ℕ}

theorem specialize (hp : 2 ≤ p) (hr : 0 < r)
    (hh : 0 < h) (budget : 2^(16*h) ≤ d*f) (long : h ≤ f)
    (fit : r*width p ≤ C*h)
    (alg : Amplified (digits hp r) F C h a b c t d e f z
      (L*blocks (d*f*(r*width p)) h)) :
    Runs hp r F C h a b c t d e f z (rateField C L*blocks (d*f*(r*width p)) h) := by
  obtain ⟨ok,all⟩ := alg
  refine ⟨ok,fun W big => ?_⟩
  obtain ⟨u,fast,time,ans⟩ := all W big
  rw [digits_len,digits_bits] at time ans
  refine ⟨u,fast,?_,?_⟩
  · have z₀ : 0 < r*width p := Nat.mul_pos hr (by unfold PackedRam.width;omega)
    have q := PackedRam.total_groups d hh z₀ fit (long.trans (Nat.le_mul_of_pos_right f z₀))
    rw [rateField,add_mul,mul_assoc (128*_)]
    exact Nat.add_le_add time ((prepare_bound hh budget fit).trans (Nat.mul_le_mul_left _ q))
  intro Q _ _ x y
  exact ⟨_,ans (arithmetic hp r Q) x y,fun φ θ root i => field_result hp φ θ Q root x y i⟩

theorem rate_log {N R : ℝ} (hp : 2 ≤ p) (hr : 0 < r)
    (hh : 0 < h) (budget : 2^(16*h) ≤ d*f) (hl : logb 2 N ≤ R*h) (hn : 1 < N) (C L : ℕ) :
    ((rateField C L*blocks (d*f*(r*width p)) h:ℕ):ℝ) ≤
      (4*R*rateField C L)*((d:ℝ)*f*logb 2 ((p^r:ℕ):ℝ)/logb 2 N) := by
  exact time_log hh budget hl hn (Nat.mul_pos hr (by unfold PackedRam.width;omega))
    (by rw [Nat.cast_mul];exact (field_log hp r).2) _

end Monic
end ThinMatmul.WordRAM
