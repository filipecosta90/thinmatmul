import MeshClock
import RamCharged
/-! Compare the packed output, the tape and the time with the
same exponential, without any assumption on the aspect ratio. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 5300
set_option cleanup.letToHave false
namespace ThinMatmul.Aspect.Mesh.Field
open Real Filter WordRAM Straight
open PackedRam (width blocks lanes blocks_min)
variable {d e f a b c t k h C n p r L w D : ℕ}
variable {x R U V Y z i j l M u : ℝ}
variable {P : ParserCharge} {T : Mesh.Tariff}


theorem volume {Q : MM a b c} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (ht : 0<t) (ok : Q.Correct) (row : d ≤ a^t) (col : f ≤ c^t)
    (cost : (Q.work:ℝ) ≤ 2^(u*(x/t))) :
    ((d*f:ℕ):ℝ) ≤ 2^(u*x) ∧ (Q.work:ℝ) ≤ 2^(u*x) := by
  have ar : area a b c ≤ Q.work := (all_areas ok ha hb hc).trans (by unfold Bilinear.work;omega)
  have ou : a*c ≤ Q.work := (le_max_right _ _).trans ar
  have pos : 0 < Q.work := (Nat.mul_pos ha hc).trans_le ou
  have bound : ((Q.work^t:ℕ):ℝ) ≤ 2^(u*x) := by
    rw [Nat.cast_pow]
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) cost t).trans
    rw [←Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    exact le_of_eq (by congr 1;field_simp)
  refine ⟨le_trans ?_ bound,le_trans ?_ bound⟩
  · exact_mod_cast (Nat.mul_le_mul row col).trans
      ((mul_pow a c t).symm.le.trans (Nat.pow_le_pow_left ou t))
  · exact_mod_cast (show Q.work ≤ Q.work^t from Nat.le_self_pow (by omega) _)

theorem target (hx : 2 ≤ x) (hm : 0 ≤ M) (s : Size) (hs : s.a+s.b ≤ R) :
    s.x + M*(logb 2 x / x)^(2/5:ℝ) ≤ 3*R+M := by
  have h₀ : 0 ≤ x := by linarith
  have l : logb 2 x ≤ x :=
    (logb_le_logb_of_le (by norm_num) (by linarith : 0 < x)
      (show x ≤ 2+x by linarith)).trans (Aspect.log_le hx)
  have f : (logb 2 x / x)^(2/5:ℝ) ≤ 1 :=
    Real.rpow_le_one (div_nonneg (Real.logb_nonneg (by norm_num) (by linarith)) h₀)
      ((div_le_one (by linarith : 0<x)).mpr l) (by norm_num)
  have hp : s.x ≤ 3*R := by
    rcases s.hb.eq_or_lt with b|b
    · have q : s.c = 0 := le_antisymm (s.cb.trans b.ge) s.hc
      unfold Size.x
      rw [q,Aspect.zero]
      linarith [s.ba]
    · exact (limits b s.ba s.hc s.cb).2.2.trans (by linarith)
  linarith [mul_le_mul_of_nonneg_left f hm]

theorem tape (v : Named a b c) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (ok : v.P.Correct) (lim : v.P.work ≤ L) (pos : 0<L) :
    v.tape.length ≤ 11*L ∧ ∀ j ∈ v.tape, j ≤ 3*L := by
  have ar : area a b c ≤ v.P.work :=
    (all_areas ok ha hb hc).trans (by unfold Bilinear.work;omega)
  have size : v.emit.width a b c ≤ L := by rw [v.width];exact max_le lim (ar.trans lim)
  refine ⟨(Tape.words _ v.fits size).trans (by omega),?_⟩
  intro j mem
  exact (Tape.word_bound _ v.fits size j mem).trans (by omega)

end ThinMatmul.Aspect.Mesh.Field
