import SectionThreeHalfLocal

/-! Reserve the initial panels for the fixed losses. The increasing part
of the bundle size is paid by the gain of the elapsed prefix. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
noncomputable section
namespace ThinMatmul.Border.Grow.Half
open Real Paired Fine
open Rate (ell)
open Tail.Toss.Root (factor slope)
variable {x δ R : ℝ} {n d q j T e : ℕ}

structure Budget (x δ R : ℝ) (n d q T : ℕ) : Prop where
  base : 128 ≤ x
  hi : 16 ≤ ell x
  small : 2 ≤ n
  size : (n:ℝ) ≤ x
  dn : d ≤ n
  qp : 1 ≤ (q:ℝ)
  rate : (q:ℝ) ≤ R*(ell x:ℝ)^2
  safe : 40000*(q:ℝ)*ell x ≤ Flex.c δ*d
  daily : (ell x:ℝ)^2 ≤ q
  dev : factor δ ≤ q
  pace : slope δ ≥ Flex.c δ
  charge : 12000*ell x ≤ Flex.c δ*T
  gain : 0 < Flex.c δ
  high : Flex.c δ ≤ 1
  tp : 0 < T
  bound : T * ell x = q

theorem budget (hd : 0<δ) (hu : δ≤1/4)
    (large : (⌈12000/Flex.c δ⌉₊:ℝ)^2 + factor δ ≤ R)
    (hl : 16 ≤ ell x) (hx : 128 ≤ x)
    (sz : 20000*R*(ell x:ℝ)^3 ≤ d) (dn : d ≤ n) (small : (n:ℝ) ≤ x) :
    ∃ q, Budget x δ R n d q (⌈12000/Flex.c δ⌉₊*ell x) := by
  let c := Flex.c δ
  let D := ⌈12000/c⌉₊
  let L := (ell x:ℝ)
  have cp : 0<c := (rates hd hu).1
  have cu : c≤1 := (rates hd hu).2
  have cover : 12000 ≤ D*c := (div_le_iff₀ cp).mp (Nat.le_ceil _)
  have dp : (1:ℝ) ≤ D := by linarith [mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) D) cu]
  have fp : 0<factor δ := by unfold factor;positivity
  have big : (D:ℝ)^2 ≤ R := by
    change (D:ℝ)^2 + factor δ ≤ R at large
    linarith
  have ll : 16 ≤ L := Fine.big hl
  have lp : 1 ≤ L := by linarith
  have lp' : 0 < L := by linarith
  have dd : (D:ℝ) ≤ R := by nlinarith
  have f : factor δ ≤ D := by
    unfold factor
    rw [div_le_iff₀ (by positivity)]
    have sq := mul_le_mul_of_nonneg_left hu (mul_nonneg (Nat.cast_nonneg (α:=ℝ) D) (sq_nonneg δ))
    unfold c Flex.c at cover
    linarith
  let T := D*ell x
  let q := T*ell x
  have qt : (T:ℝ) = D*L := Nat.cast_mul ..
  have eq : (q:ℝ) = D*L^2 := by unfold q;rw [Nat.cast_mul,qt];unfold L;ring
  have dq : (D:ℝ) ≤ q := eq.symm ▸ le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ lp)
  have qp := dp.trans dq
  have safe : 40000*(q:ℝ)*L ≤ c*d := by
    have cost := mul_le_mul_of_nonneg_left sz cp.le
    have pay := mul_le_mul_of_nonneg_right cover (show 0 ≤ (D:ℝ)*L^3 by positivity)
    have price := mul_le_mul_of_nonneg_right big (show 0 ≤ c*L^3 by positivity)
    change c*(20000*R*L^3) ≤ c*d at cost
    rw [eq]
    linarith only [pay,price,cost,show 0 ≤ (D:ℝ)*L^3 by positivity]
  refine ⟨q,hx,hl,?_,small,dn,qp,?_,safe,?_,f.trans dq,?_,?_,cp,cu,?_,rfl⟩
  · have h : (2:ℝ) ≤ n := by
      linarith [mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) d) cu,
        mul_le_mul qp lp zero_le_one (by linarith), Nat.cast_le (α:=ℝ) |>.mpr dn]
    exact_mod_cast h
  · rw [eq];exact mul_le_mul_of_nonneg_right dd (by positivity)
  · rw [eq];exact le_mul_of_one_le_left (by positivity) dp
  · unfold Tail.Toss.Root.slope Flex.c
    linarith [mul_le_mul_of_nonneg_left hu (sq_nonneg δ),sq_nonneg δ]
  · rw [qt]
    change 12000*L ≤ c*(D*L)
    linarith only [mul_le_mul_of_nonneg_right cover lp'.le]
  · apply Nat.cast_pos (α:=ℝ) |>.mp
    rw [qt]
    positivity

namespace Budget
variable (h : Budget x δ R n d q T)
include h
theorem span : 40000*(q:ℝ)*ell x ≤ n :=
  h.safe.trans ((mul_le_of_le_one_left (Nat.cast_nonneg _) h.high).trans (Nat.cast_le.mpr h.dn))

theorem local_bound (cost : T*j ≤ T*(4*ell x+1)+(0+e)) :
    12000*(j:ℝ)*ell x ≤ 60000*((q:ℝ)*ell x) + Flex.c δ*e := by
  have c : (T:ℝ)*j ≤ T*(4*(ell x:ℝ)+1)+e := by exact_mod_cast (by simpa using cost :
    T*j ≤ T*(4*ell x+1)+e)
  have u := mul_le_mul_of_nonneg_left c h.gain.le
  have l := Fine.big h.hi
  have dbl : (ell x:ℝ)*ell x ≤ q := by rw [←sq];exact h.daily
  have z : 12000*(ell x:ℝ) * ((j:ℝ)-(4*ell x+1)) ≤ Flex.c δ*e := by
    rcases le_total (j:ℝ) (4*ell x+1) with le|le
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr le)).trans
        (mul_nonneg h.gain.le (by positivity))
    linarith only [u,mul_le_mul_of_nonneg_right h.charge (sub_nonneg.mpr le)]
  have v : (ell x:ℝ) ≤ q := by nlinarith
  linarith only [z,dbl,v,le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) (ell x)) h.qp,mul_le_mul_of_nonneg_right v (Nat.cast_nonneg (α:=ℝ) (ell x)),l]

theorem local_spec (cost : T*j ≤ T*(4*ell x+1)+(0+e)) (top : e ≤ n)
    (lo : 4*ell x ≤ j) : Local x n q j := by
  have c := h.local_bound cost
  have high : Flex.c δ*e ≤ n := (mul_le_of_le_one_left (Nat.cast_nonneg _) h.high).trans
    (Nat.cast_le.mpr top)
  have l := Fine.big h.hi
  have w := mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) q)
  have v := h.span
  exact ⟨h.base,h.hi,h.small,h.size,h.qp,by exact_mod_cast lo,by linarith,by linarith⟩

end Budget
end ThinMatmul.Border.Grow.Half
end
