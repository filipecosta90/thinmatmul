import MeshIssued
import MeshRound

/-! Uniform integer supply for all three scales, including real
aspects. The change of gain costs at most 256d bits on each side. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5300
set_option cleanup.letToHave false
namespace ThinMatmul.Aspect.Mesh
open Scale
open Splits.Mesh (Guard makeSize emit)
open ShortListScale (Φ)
open Population (r ell)
open SingleRun (loan)
open ThinMatmul.Shape (gain)
variable {a b c n d i j k M B : ℕ} {s : Size}

open Filter

theorem shifted {x y : ℝ} (hn : 513 ≤ n) (d : ℕ) (diff : |y-x| ≤ 128/n) :
    2*(n:ℝ)*d*x - 600100*d ≤ 2*n*d*y - (300001:ℝ)*d ∧
    2*(n:ℝ)*d*y + 300001*d ≤ 2*n*d*x + (600100:ℝ)*d := by
  have p : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have z := (le_div_iff₀ p).mp diff
  have l := mul_le_mul_of_nonneg_right (neg_le_abs (y-x)) p.le
  have u := mul_le_mul_of_nonneg_right (le_abs_self (y-x)) p.le
  have q := Nat.cast_nonneg (α:=ℝ) d
  constructor <;> linarith only [mul_le_mul_of_nonneg_right (l.trans z) q,
    mul_le_mul_of_nonneg_right (u.trans z) q,q]

theorem supply :
    ∃ N : ℕ, 513 ≤ N ∧ Supply 150001 600100 N (@Issued) := by
  obtain ⟨N,h⟩ := SingleRun.eventual_loan 1 300000
  refine ⟨max 513 N,le_max_left ..,?_⟩
  intro s curve n hn d data bound
  have tiny : (4*loan 300000 n)^3 ≤ n^2 := by simpa only [one_mul] using h n (by omega)
  have big : 513 ≤ n := by omega
  have hd : n*r n*ell n ≤ d := by rw [Nat.mul_assoc];exact data.many
  have hu := data.cap big (by norm_num)
  obtain ⟨a,b,c,p,q,l,fit,f,near⟩ := Splits.Mesh.approximate curve.pos big bound
  let g : Guard a b c n d := ⟨p,q,l,f,big,hd,hu,tiny⟩
  let u := emit a b c n d g
  refine ⟨⟨_,_,u,Issued.ints g fit,?_,?_,?_⟩⟩
  · refine le_trans (exp_mono ?_) u.issued
    norm_num
    linarith [Nat.cast_nonneg (α:=ℝ) d]
  · intro i
    refine le_trans (exp_mono ?_) (u.low i)
    rw [Nat.cast_ofNat]
    exact (shifted big d (near i)).1
  · intro i
    refine (u.high i).trans (exp_mono ?_)
    rw [Nat.cast_ofNat]
    exact (shifted big d (near i)).2

end ThinMatmul.Aspect.Mesh
