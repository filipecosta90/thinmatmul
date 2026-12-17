import StraightRoute
import StraightUniversal

namespace ThinMatmul.Aspect
open Real (logb)
open Straight (MM)
open Shape (omega omega_cycle omega_swap)
noncomputable section

def AnyShape (D : ℝ) :=
  ∀ (s : Size) (a b c : ℝ), [a,b,c].Perm [s.a,s.b,s.c] →
    ∃ P : MM (side a) (side b) (side c), P.Correct ∧ (P.work:ℝ) ≤ 2^(s.x+D*(1+s.err))

variable {a b c D N C : ℝ}

private theorem sorted (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ∃ s : Size, [a,b,c].Perm [s.a,s.b,s.c] ∧
      (0 < a → 0 < b → 0 < c → s.x = omega a b c) := by
  have cyc (x y z : ℝ) : [x,y,z].Perm [y,z,x] :=
    (List.Perm.swap y x [z]).trans (.cons _ (.swap z x []))
  rcases le_total b a with ab|ba
  · rcases le_total c b with bc|cb
    · refine ⟨⟨a,b,c,hc,bc,ab⟩,.refl _,fun _ _ p => ?_⟩
      exact ite_eq_right p.ne'
    rcases le_total c a with ac|ca
    · refine ⟨⟨a,c,b,hb,cb,ac⟩,.cons _ (.swap _ _ _),fun pa pb pc => ?_⟩
      change exponent a c b = _
      rw [exponent,ite_eq_right pb.ne',omega_swap pa pc pb,omega_cycle pc pa pb]
    · refine ⟨⟨c,a,b,hb,ab,ca⟩,(cyc c a b).symm,fun pa pb pc => ?_⟩
      change exponent c a b = _
      rw [exponent,ite_eq_right pb.ne',omega_cycle pc pa pb]
  · rcases le_total c a with ac|ca
    · refine ⟨⟨b,a,c,hc,ac,ba⟩,.swap _ _ _,fun pa pb pc => ?_⟩
      change exponent b a c = _
      rw [exponent,ite_eq_right pc.ne',omega_swap pb pa pc]
    rcases le_total c b with bc|cb
    · refine ⟨⟨b,c,a,ha,ca,bc⟩,cyc ..,fun pa pb pc => ?_⟩
      change exponent b c a = _
      rw [exponent,ite_eq_right pa.ne',omega_cycle pa pb pc]
    · refine ⟨⟨c,b,a,ha,ba,cb⟩,(cyc a b c).trans (.swap _ _ _),fun pa pb pc => ?_⟩
      change exponent c b a = _
      rw [exponent,ite_eq_right pa.ne',omega_swap pc pb pa,omega_cycle pa pb pc]

theorem side_log {v : ℕ} (hv : 0 < v) : side (logb 2 v) = v := by
  rw [side,Real.rpow_logb (by norm_num) (by norm_num) (by positivity),Nat.ceil_natCast]

theorem AnyShape.dimensions (T : AnyShape D) {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    ∃ s : Size, [logb 2 x,logb 2 y,logb 2 z].Perm [s.a,s.b,s.c] ∧
      ∃ P : MM x y z, P.Correct ∧ (P.work:ℝ) ≤ 2^(s.x + D*(1+s.err)) := by
  have lg {a : ℕ} (h : 0 < a) := Real.logb_nonneg (by norm_num : (1:ℝ) < 2)
    (show (1:ℝ) ≤ a by exact_mod_cast h)
  obtain ⟨s,p,_⟩ := sorted (lg hx) (lg hy) (lg hz)
  have h := T s _ _ _ p
  rw [side_log hx,side_log hy,side_log hz] at h
  exact ⟨s,p,h⟩

theorem side_scale (h : 0 < N) (a : ℝ) : side (a*logb 2 N) = ⌈N^a⌉₊ := by
  rw [side,mul_comm,Real.rpow_mul (by norm_num),Real.rpow_logb (by norm_num) (by norm_num) h]

theorem AnyShape.scaled (T : AnyShape D) (s : Size) (h : 1 < N)
    (p : [a,b,c].Perm [s.a,s.b,s.c]) :
    let L := logb 2 N
    let pos : 0 < L := Real.logb_pos (by norm_num) h
    ∃ P : MM ⌈N^a⌉₊ ⌈N^b⌉₊ ⌈N^c⌉₊, P.Correct ∧
      (P.work:ℝ) ≤ N^(s.x+D*(1+(s.scale L pos).err)/L) := by
  intro L pos
  have hn : 0 < N := by linarith
  have eq := T (s.scale L pos) (a*L) (b*L) (c*L) (p.map (· * L))
  unfold L at eq
  rw [side_scale hn,side_scale hn,side_scale hn] at eq
  obtain ⟨P,ok,t⟩ := eq
  refine ⟨P,ok,t.trans_eq ?_⟩
  rw [homogeneous]
  change (2:ℝ)^(s.x*L + D*(1+(s.scale L pos).err)) = _
  rw [show s.x*L + D*(1+(s.scale L pos).err) =
    L*(s.x+D*(1+(s.scale L pos).err)/L) by field_simp,Real.rpow_mul (by norm_num),
    show (2:ℝ)^L = N from Real.rpow_logb (by norm_num) (by norm_num) hn]

theorem AnyShape.fixed (T : AnyShape D) (hd : 0 ≤ D) (hc : 1 ≤ C)
    (ha : 0 < a) (hb : 0 < b) (hz : 0 < c)
    (compact : a ≤ C ∧ b ≤ C ∧ c ≤ C)
    (h : 1 < N) (large : 2*C+2 ≤ logb 2 N) :
    ∃ P : MM ⌈N^a⌉₊ ⌈N^b⌉₊ ⌈N^c⌉₊, P.Correct ∧
      (P.work:ℝ) ≤ N^(omega a b c + D*(1+4*C)*(logb 2 (logb 2 N)/logb 2 N)^(2/5:ℝ)) := by
  obtain ⟨s,p,u⟩ := sorted ha.le hb.le hz.le
  have small (v) (m : v ∈ [s.a,s.b,s.c]) : v ≤ C := by
    have e := p.mem_iff.mpr m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl|rfl <;> tauto
  have size := add_le_add (small s.a (by simp)) (small s.b (by simp))
  have pos := Real.logb_pos (by norm_num : (1:ℝ) < 2) h
  have bound := err_scaled s pos (by linarith : 1 ≤ 2*C) (by linarith) large
  obtain ⟨P,ok,w⟩ := T.scaled s h p
  refine ⟨P,ok,w.trans (Real.rpow_le_rpow_of_exponent_le h.le ?_)⟩
  rw [u ha hb hz]
  apply add_le_add_right
  rw [div_le_iff₀ pos]
  exact (mul_le_mul_of_nonneg_left bound hd).trans_eq (by ring)

end
end ThinMatmul.Aspect
