import ListGeometry

/-!
# Work of the two vector maps under tensor powers

Each step transforms one coordinate and leaves the other t−1
coordinates passive. The largest intermediate dimension is at most
the common area bound for one factor. The two charges then sum before
absorbing the number of coordinates into the exponential bound.
-/
namespace ThinMatmul.BudgetTransfer
open ShortListScale

variable {n q t d C I x y k r U V a b : ℕ}

private theorem power_charge (p : WideList.Parameters n (Φ n) q t d) :
    (t:ℝ)*(area I x y*factor C d)^t ≤
      area (I^t) (x^t) (y^t)*factor (3*C+2:ℕ) q := by
  have tq : t ≤ q := by
    have h := p.shapes.2.2.2.2.1
    have h' := Nat.mul_le_mul_left t p.pos
    omega
  have three : d*t ≤ 3*q := by
    have := p.shapes.2.2.2.1
    omega
  have le : t * (2^(C*d))^t ≤ 2^((3*C+2)*q) := by
    have low : t ≤ 2^q := tq.trans Nat.lt_two_pow_self.le
    refine (Nat.mul_le_mul_right _ low).trans ?_
    rw [← Nat.pow_mul,← Nat.pow_add]
    apply Nat.pow_le_pow_right (by decide)
    nlinarith only [Nat.mul_le_mul_left C three,Nat.zero_le q]
  have eq (a b : ℕ) : factor a b = ((2^(a*b):ℕ):ℝ) := by
    rw [factor,← Nat.cast_mul,Real.rpow_natCast,Nat.cast_pow,Nat.cast_ofNat]
  have bound : (t:ℝ)*(factor C d)^t ≤ factor (3*C+2:ℕ) q := by
    rw [eq,eq]
    exact_mod_cast le
  have shape : area (I^t) (x^t) (y^t) = (area I x y)^t := by
    simp only [area,Nat.cast_pow,mul_pow]
  rw [shape,mul_pow,mul_left_comm]
  exact mul_le_mul_of_nonneg_left bound (pow_nonneg area_pos _)

/-- Only nonemptiness and containment are needed for the side programs. -/
structure Fits (I x y k : ℕ) : Prop where
  copies : 0 < I
  nonempty : 0 < k
  fits : k ≤ min x y

theorem Shape.toFits {A : ℝ} (s : Shape n q I x y k A) : Fits I x y k :=
  ⟨s.copies,s.nonempty,s.fits⟩

theorem vector_cost (p : WideList.Parameters n (Φ n) q t d)
    (s : Fits I x y k) (size : (r:ℝ) ≤ area I x y*factor C d)
    (work : (U:ℝ)+V ≤ area I x y*factor C d)
    (A : a ≤ (if t=0 then 1 else t*U*(max (I*(y*k)) r)^(t-1)))
    (B : b ≤ (if t=0 then 1 else t*V*(max r (I*(x*k)))^(t-1))) :
    ((r^t:ℕ):ℝ) ≤ area (I^t) (x^t) (y^t)*factor (3*C+2:ℕ) q ∧
    (a:ℝ)+b ≤ area (I^t) (x^t) (y^t)*factor (3*C+2:ℕ) q := by
  let m := area I x y*factor C d
  have pos := p.positive.2.1
  have one_t : 1 ≤ (t:ℝ) := by exact_mod_cast pos
  have mp : 0 ≤ m := (Nat.cast_nonneg _).trans size
  have base : ((I*(x*y):ℕ):ℝ) ≤ m := by
    rw [Nat.cast_mul,Nat.cast_mul]
    exact le_mul_of_one_le_right area_pos (one (by positivity) _)
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp s.fits
  have right : ((max (I*(y*k)) r:ℕ):ℝ) ≤ m := by
    rw [Nat.cast_max]
    refine max_le (le_trans ?_ base) size
    exact_mod_cast (show I*(y*k) ≤ I*(x*y) by rw [Nat.mul_comm y k]; gcongr)
  have out : ((max r (I*(x*k)):ℕ):ℝ) ≤ m := by
    rw [Nat.cast_max]
    refine max_le size (le_trans ?_ base)
    exact_mod_cast (show I*(x*k) ≤ I*(x*y) by gcongr)
  have charge {j u v : ℕ} (low : j ≤ if t=0 then 1 else t*u*v^(t-1))
      (hv : (v:ℝ) ≤ m) :
      (j:ℝ) ≤ t*(u:ℝ)*m^(t-1) := by
    rw [ite_eq_right pos.ne'] at low
    have lo : (j:ℝ) ≤ t*(u:ℝ)*(v:ℝ)^(t-1) := by exact_mod_cast low
    exact lo.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hv _)
      (by positivity))
  have top := power_charge (I := I) (x := x) (y := y) (C := C) p
  constructor
  · rw [Nat.cast_pow]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) size t).trans
      ((le_mul_of_one_le_left (pow_nonneg mp t) one_t).trans top)
  · calc
      _ ≤ t*(U:ℝ)*m^(t-1)+t*(V:ℝ)*m^(t-1) := add_le_add (charge A right) (charge B out)
      _ = t*((U:ℝ)+V)*m^(t-1) := by ring
      _ ≤ t*m*m^(t-1) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left work (Nat.cast_nonneg _)) (pow_nonneg mp _)
      _ = t*m^t := by rw [mul_assoc,← pow_succ',Nat.sub_add_cancel pos]
      _ ≤ _ := top

end ThinMatmul.BudgetTransfer
