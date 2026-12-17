import MeshInterface

/-! The feasibility test is entirely integral. For a dimension triple
with area sum D, the i-th gain is the integer Gᵢ divided by D².
Squaring the two nonnegative sides removes the square root. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace ThinMatmul.Aspect.Splits.Mesh
open MultiState (Leg)
open Population (r ell)
open SingleRun (loan)
open ThinMatmul.Shape (gain)
open ThinMatmul.IntegerChoice (areaSum opposite gainNumerator)
variable {a b c n d : ℕ}

structure Guard (a b c n d : ℕ) : Prop where
  pos : 0 < c
  cb : c ≤ b
  ba : b ≤ a
  floor : ∀ i, 1/(18*√(n:ℝ)) ≤ gain a b c i
  big : 513 ≤ n
  many : n*r n*ell n ≤ d
  cap : d ≤ n^5
  tiny : (4*loan 300000 n)^3 ≤ n^2

def clears (a b c n : ℕ) (i : Leg) : Bool :=
  decide ((areaSum a b c)^4 ≤ 324*n*(gainNumerator (opposite a b c) i)^2)

def accept (a b c n d : ℕ) : Bool :=
  decide (0 < c ∧ c ≤ b ∧ b ≤ a ∧ 513 ≤ n ∧ n*r n*ell n ≤ d ∧
    d ≤ n^5 ∧ (4*loan 300000 n)^3 ≤ n^2) &&
  clears a b c n .x && clears a b c n .y && clears a b c n .z

private theorem rid_sqrt {g : ℝ} {D G : ℕ} (pos : 0<D)
    (big : 0<n) (eq : g*(D:ℝ)^2=G) :
    D^4 ≤ 324*n*G^2 ↔ 1/(18*√(n:ℝ)) ≤ g := by
  have cast : D^4 ≤ 324*n*G^2 ↔ (D:ℝ)^4 ≤ 324*n*(G:ℝ)^2 := by
    exact_mod_cast Iff.rfl
  have p : 0 < (D:ℝ)^2 := by positivity
  have v : 0 < 18*√(n:ℝ) := by positivity
  have ex : (D:ℝ)^2 ≤ G*(18*√(n:ℝ)) ↔ 1/(18*√(n:ℝ)) ≤ g := by
    conv_rhs => rw [div_le_iff₀ v,← mul_le_mul_iff_left₀ p]
    rw [← eq]
    ring_nf
  rw [cast,← ex,← sq_le_sq₀ p.le (by positivity)]
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  ring_nf

theorem clears_iff (ha : 0<a) (hb : 0<b) (hc : 0<c) (hn : 0<n) (i : Leg) :
    clears a b c n i = true ↔ 1/(18*√(n:ℝ)) ≤ gain a b c i := by
  rw [clears,decide_eq_true_eq]
  have w := IntegerChoice.shape ha hb hc
  exact rid_sqrt w.positive hn (IntegerChoice.scaled w i)

theorem accept_iff : accept a b c n d = true ↔ Guard a b c n d := by
  simp only [accept,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨p,c₁,b₁,big,many,cap,tiny⟩,x⟩,y⟩,z⟩
    have t := clears_iff (p.trans_le (c₁.trans b₁)) (p.trans_le c₁) p (by omega : 0<n)
    exact ⟨p,c₁,b₁,fun i => (t i).mp (by cases i <;> assumption),big,many,cap,tiny⟩
  · intro h
    have t (i) := (clears_iff (h.pos.trans_le (h.cb.trans h.ba)) (h.pos.trans_le h.cb)
      h.pos (by have := h.big;omega : 0<n) i).mpr (h.floor i)
    exact ⟨⟨⟨⟨h.pos,h.cb,h.ba,h.big,h.many,h.cap,h.tiny⟩,t _⟩,t _⟩,t _⟩

def makeSize (a b c : ℕ) (p : 0<c) (cb:c≤b) (ba:b≤a) : Size :=
  ⟨a,b,c,(Nat.cast_pos.mpr p).le,Nat.cast_le.mpr cb,Nat.cast_le.mpr ba⟩

end ThinMatmul.Aspect.Splits.Mesh
