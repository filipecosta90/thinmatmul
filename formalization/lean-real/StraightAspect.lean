import StraightTiling
import AspectRates

namespace ThinMatmul.Aspect
open Straight (MM)
noncomputable section

def side (x : ℝ) := ⌈(2:ℝ)^x⌉₊

def Circuit (s : Size) (w : ℝ) := s.a + s.b ≤ w ∧
  ∃ P : MM (side s.a) (side s.b) (side s.c), P.Correct ∧ (P.work:ℝ) ≤ 2^w

theorem low_side (x : ℝ) : (2:ℝ)^x ≤ side x := Nat.le_ceil _

theorem side_pos (x : ℝ) : 0 < side x := Nat.ceil_pos.mpr (by positivity)

theorem high_side {x : ℝ} (h : 0 ≤ x) : (side x:ℝ) ≤ 2^(x+1) := by
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2),Real.rpow_one]
  exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ (2:ℝ)^x)).le.trans
    (by linarith [Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) h])

theorem side_mono {x y : ℝ} (h : x ≤ y) : side x ≤ side y :=
  Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) h)

theorem side_mul {x y z : ℝ} (le : x ≤ y+z) : side x ≤ side y*side z := by
  apply Nat.ceil_le.mpr
  rw [Nat.cast_mul]
  apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) le).trans
  rw [Real.rpow_add (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul (low_side _) (low_side _) (by positivity) (by positivity)

theorem Size.area (s : Size) : s.a+s.b ≤ s.x := by
  rcases s.hb.eq_or_lt with h|h
  · have hc := s.hc.antisymm' (s.cb.trans_eq h.symm)
    rw [Size.x,hc,zero]
  exact (limits h s.ba s.hc s.cb).1

theorem Size.pair (s : Size) :
    (side s.a:ℝ)*side s.c ≤ 2^(s.a+s.b+2) := by
  apply (mul_le_mul (high_side (s.hb.trans s.ba)) (high_side s.hc)
    (by positivity) (by positivity)).trans
  rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [s.cb])

theorem Circuit.mono {s : Size} {w v : ℝ} (h : Circuit s w) (le : w ≤ v) : Circuit s v := by
  obtain ⟨e,P,hp,hq⟩ := h
  exact ⟨e.trans le,P,hp,hq.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) le)⟩

theorem Circuit.direct {K : ℝ} (hk : 4 ≤ K) (s : Size) : Circuit s (s.x + K*(1+s.b)) := by
  have h : 4*(1+s.b) ≤ K*(1+s.b) := mul_le_mul_of_nonneg_right hk (by linarith [s.hb])
  obtain ⟨P,c,_,w⟩ := Straight.direct (side s.a) (side s.b) (side s.c)
  refine ⟨by linarith [s.hb,s.area],P,c,?_⟩
  apply (Nat.cast_le (α:=ℝ) |>.mpr w).trans
  push_cast
  apply (mul_le_mul_of_nonneg_left (mul_le_mul s.pair (high_side s.hb)
    (by positivity) (by positivity)) (by norm_num : (0:ℝ)≤2)).trans
  rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  have twice (z : ℝ) : (2:ℝ)*2^z = 2^(1+z) := by
    rw [Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_one]
  rw [twice]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [s.hb,s.area])

theorem Circuit.cover {K : ℝ} (hk : 4 ≤ K) (s t : Size) {w : ℝ}
    (ha : t.a ≤ s.a) (hb : t.b = s.b) (hc : s.c ≤ t.c)
    (h : Circuit t w) : Circuit s (w+(s.a-t.a)+K) := by
  obtain ⟨e,P,hp,hq⟩ := h
  have rows : side s.a ≤ side (s.a-t.a)*side t.a := side_mul (by linarith)
  obtain ⟨Q,ok,_,le⟩ := Straight.Bilinear.tile hp (side_pos _) (side_pos _) rows
    (b:=1) (j:=side s.b) (by rw [hb,one_mul]) (c:=1) (k:=side s.c)
    (by rw [one_mul]; exact side_mono hc)
  refine ⟨by linarith,Q,ok,?_⟩
  apply (Nat.cast_le (α:=ℝ) |>.mpr le).trans
  push_cast
  rw [mul_one,mul_one]
  have extra : (P.work:ℝ) + side t.a * side t.c ≤ 2^(w+3) := by
    have a := t.pair.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (show t.a+t.b+2 ≤ w+2 by linarith))
    rw [Real.rpow_add (by norm_num : (0:ℝ)<2)] at a ⊢
    norm_num at a ⊢
    linarith [show 0 ≤ (2:ℝ)^w by positivity]
  apply (mul_le_mul (high_side (sub_nonneg.mpr ha)) extra (by positivity) (by positivity)).trans
  rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

end
end ThinMatmul.Aspect
