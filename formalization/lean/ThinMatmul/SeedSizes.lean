import ThinMatmul.StagedFormula
import ThinMatmul.Boundary

/-!
Explicit finite inequalities for the conclusion of the four-label construction.
T is the principal number of bits n^9. Each of the small losses
is bounded by L bits. Choosing n so that 8hL ≤ T suffices for
η=1/h, including the two bits lost by cropping the copy count.
-/
namespace ThinMatmul.SeedSizes
variable {T L h b k d H a r m s n R C : Nat}

theorem root (pd : 0 < d) : ∃ H, 0 < H ∧ H*H ≤ d ∧ d < (H+1)*(H+1) := by
  obtain ⟨H,lo,hi⟩ := Boundary.largest (P := fun i => i*i ≤ d)
    (by simp) (d+1) (by
      have h : d+1 ≤ (d+1)*(d+1) := Nat.le_mul_of_pos_right _ (by omega)
      omega)
  exact ⟨H,by by_cases hz : H = 0 <;> simp_all <;> omega, lo,Nat.lt_of_not_ge hi⟩

theorem dimensions (low : 2^(2*T) ≤ d*(b*b)*2^L)
    (high : d*(b*b) ≤ 2^(2*(T+L)))
    (hp : 0 < H) (fit : H*H ≤ d) (top : d < (H+1)*(H+1)) :
    2^T ≤ H*b*2^(L+1) ∧ H*b ≤ 2^(T+L) := by
  have loss := Copies.Formula.loss hp top b
  have h1 := Nat.mul_le_mul_right (2^L) loss
  have h2 := Nat.mul_le_mul_right (b*b) fit
  constructor
  · apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [← Nat.pow_mul,Nat.mul_comm T 2,Nat.mul_pow,← Nat.pow_mul]
    have h3 := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show L+2 ≤ (L+1)*2 by omega)
    have h4 := Nat.mul_le_mul_left ((H*b)^2) h3
    rw [Nat.pow_add] at h4
    rw [Nat.pow_two (H*b)] at h4
    grind
  · apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [← Nat.pow_mul,Nat.mul_comm (T+L),Nat.pow_two]
    grind

theorem allowance (ph : 2 < h) (pl : 0 < L) (room : 8*h*L ≤ T) :
    (4*L+2)*h + (L+1) ≤ T ∧ h*L + (h-2)*L ≤ 2*T := by
  have h1 : L ≤ h*L := Nat.le_mul_of_pos_left _ (by omega)
  have h2 : h ≤ h*L := Nat.le_mul_of_pos_right _ pl
  have h3 := Nat.mul_le_mul_right L (Nat.sub_le h 2)
  grind

theorem cheap (ph : 2 < h) (pl : 0 < L) (room : 8*h*L ≤ T)
    (side : 2^T ≤ s*2^(L+1)) : (2^(4*L+2))^h ≤ s := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 2) (n := L+1))
  rw [← Nat.pow_mul,← Nat.pow_add]
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (allowance ph pl room).1) side

theorem wide (ph : 2 < h) (pl : 0 < L) (room : 8*h*L ≤ T)
    (side : s ≤ 2^(T+L)) (bits : 2^T ≤ k^2 * 2^L) :
    s^(h-2) ≤ k^(2*h) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 2) (n := L*h))
  calc
    _ ≤ (2^(T+L))^(h-2)*2^(L*h) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left side _)
    _ ≤ (2^T)^h := by
      rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      have h1 := (allowance ph pl room).2
      have h2 := congrArg (T*·) (Nat.sub_add_cancel (show 2 ≤ h by omega))
      grind
    _ ≤ _ := by
      have hh := Nat.pow_le_pow_left bits h
      rw [Nat.mul_pow,← Nat.pow_mul k,← Nat.pow_mul 2 L] at hh
      exact hh

theorem costs (pd : d*(b*b) ≤ 4*s*s)
    (base : r ≤ d*(b*b)*2^L) (degree : a ≤ 2^L)
    (small : (2^(4*L+2))^h ≤ s) :
    (r*2^L*(a*a))^h ≤ (s*s)^h*s := by
  have h1 : r*2^L*(a*a) ≤ (s*s)*2^(4*L+2) := by
    apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_right _
      (Nat.le_trans base (Nat.mul_le_mul_right _ pd))) (Nat.mul_le_mul degree degree))
    rw [Nat.pow_add, Nat.mul_comm 4 L,Nat.pow_mul]
    grind
  have h2 := Nat.pow_le_pow_left h1 h
  rw [Nat.mul_pow (s*s)] at h2
  exact Nat.le_trans h2 (Nat.mul_le_mul_left _ small)

theorem few (pd : d*(b*b) ≤ 4*s*s) (gap : 4*h+2 ≤ n^3)
    (stored : m*a*2^(n^3) ≤ d*(b*b)) : 16^h*(m*a) ≤ s*s := by
  have h1 := Nat.pow_le_pow_right (by decide : 0 < 2) gap
  rw [Nat.pow_add, Nat.pow_mul] at h1
  have h2 := Nat.mul_le_mul_left (m*a) h1
  grind


/-- The paper uses R at most 2√n. Losses of C·R·n^8 bits
fit both width and rank budgets for a single explicit choice of n. -/
theorem scale (ph : 2 < h) (pc : 0 < C) (pr : 0 < R) (mesh : R*R ≤ 4*n)
    (big : 4*(8*h*C)^2 ≤ n) :
    let L := C*R*n^8
    0 < L ∧ 8*h*L ≤ n^9 ∧ 4*h+2 ≤ n^3 := by
  have cap : 8*h*C*R ≤ n := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [Nat.mul_pow,Nat.pow_two R,Nat.pow_two n]
    have h1 := Nat.mul_le_mul_left ((8*h*C)^2) mesh
    have h2 := Nat.mul_le_mul_right n big
    grind
  have plain : 8*h ≤ n := Nat.le_trans (Nat.le_trans
    (Nat.le_mul_of_pos_right _ pc) (Nat.le_mul_of_pos_right _ pr)) cap
  have pn : 0 < n := by omega
  refine ⟨Nat.mul_pos (Nat.mul_pos pc pr) (Nat.pow_pos pn),?_,?_⟩
  · have := Nat.mul_le_mul_right (n^8) cap
    rw [Nat.pow_succ n 8]; grind
  · have h3 := Nat.pow_le_pow_right pn (by decide : 1 ≤ 3)
    rw [Nat.pow_one] at h3
    omega

open Lean.Grind ThinMatmul.Copies ThinMatmul.FiniteFormula
universe u v w
variable {K : Type u} {U : Type v} {E : Type w} [CommRing K] [CommRing U] [CommRing E]
  {S : Type} [DecidableEq S] {t P steps : Nat}

/-- Data still needed from the construction in the four-label construction, before the
path expansion, descent, reduction of copies and final scaling. -/
structure BatchBounds (F : Staged E S d b k r t P steps) (a n L : Nat) : Prop where
  copies : 0 < d
  size : 0 < b
  low : 2^(2*n^9) ≤ d*(b*b)*2^L
  high : d*(b*b) ≤ 2^(2*(n^9+L))
  crop : k ≤ b
  width : 2^(n^9) ≤ k^2*2^L
  products : r ≤ d*(b*b)*2^L
  degree : a ≤ 2^L
  paths : ∀ s, (F.plan.expand steps s).length ≤ 2^L
  stored : F.cache.length*a*2^(n^3) ≤ d*(b*b)
  correct : F.Correct

theorem extract (F : Staged E S d b k r t P steps)
    (D : Coordinates U E a) (f : Hom U K)
    (hF : BatchBounds F a n L) (ph : 2 < h) (pl : 0 < L)
    (room : 8*h*L ≤ n^9) (gap : 4*h+2 ≤ n^3) :
    ExistsFormula K (2^(n^9+L)) h := by
  obtain ⟨H,hp,fit,top⟩ := root hF.copies
  obtain ⟨lo,hi⟩ := dimensions hF.low hF.high hp fit top
  have c := cheap ph pl room lo
  have side : 2 ≤ H*b := by
    have tmp : 1 ≤ (4*L+2)*h := Nat.mul_pos (by omega) (by omega)
    rw [← Nat.pow_mul] at c
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) tmp) c
  have loss := Formula.loss hp top b
  exact F.finish D f hF.correct hF.paths hp hF.size fit side hi
    (Nat.le_trans hF.crop (Nat.le_mul_of_pos_left _ hp)) (wide ph pl room hi hF.width)
    (costs loss hF.products hF.degree c)
    (few loss gap hF.stored)

end ThinMatmul.SeedSizes
