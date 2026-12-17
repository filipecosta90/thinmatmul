import GlobalBorderShape
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4800
noncomputable section
namespace ThinMatmul.Border.Global
universe u
open Real Aspect Filter
variable {K : Type u} [Field K] {a b c x y D : ℝ}

variable {X : ℕ}

theorem Core.mid (h : Core K D X) (hd : 0 ≤ D) (s : Size) (large : 1 ≤ s.b)
    (base : (X:ℝ) ≤ s.b) (mid : s.a ≤ s.b^2) :
    Cost K s.a s.b s.c (s.x+25*D*(logb 2 (2+s.b))^2+1) := by
  have hb : 0<s.b := by linarith
  have ha := hb.trans_le s.ba
  obtain ⟨pos,_,eq,_⟩ := Aspect.pad hb s.ba s.hc s.cb
  obtain ⟨z,hz,x,y,w⟩ := curve_fit ha hb pos
  have low : s.x ≤ (⌈s.x⌉₊:ℝ) := Nat.le_ceil _
  have hi : (⌈s.x⌉₊:ℝ) ≤ s.x+1 := (Nat.ceil_lt_add_one (hb.le.trans s.bx)).le
  have lim := (limits hb s.ba s.hc s.cb).2.2
  have cap := scale_le (X:=⌈s.x⌉₊) large (by change s.x ≤ _ at lim;linarith)
  have ok := h _ (Nat.cast_le (α:=ℝ) |>.mp (base.trans (s.bx.trans low))) z hz
  rw [←show s.x = _ from eq] at x y w
  have mul (i : Fin 3) := mul_le_mul_of_nonneg_left low (gain_range hz i).1
  have step := pow_le_pow_left₀ (Nat.cast_nonneg _) cap 2
  apply ok.mono (y.symm.le.trans (mul 1)) (w.symm.le.trans (mul 2))
    ((le_max_left ..).trans (x.symm.le.trans (mul 0)))
  linarith only [hi,mul_le_mul_of_nonneg_left step hd]

def constant (D : ℝ) (X : ℕ) := 25*D+X+6

theorem Core.sorted (h : Core K D X) (hd : 0≤D) (s : Size) :
    Cost K s.a s.b s.c (s.x+constant D X*(logb 2 (2+s.b))^2) := by
  have l := Aspect.log_one s.hb
  have l2 : 1 ≤ (logb 2 (2+s.b))^2 := by nlinarith
  have c : (X:ℝ)+6 ≤ ((X:ℝ)+6)*(logb 2 (2+s.b))^2 :=
    le_mul_of_one_le_right (by positivity) l2
  unfold constant
  by_cases small : s.b ≤ (X:ℝ)+1
  · exact (ordinary K s).mono le_rfl le_rfl le_rfl (by
      linarith only [small,c,mul_nonneg hd (sq_nonneg (logb 2 (2+s.b)))])
  have large : 1 ≤ s.b := by linarith
  have base : (X:ℝ) ≤ s.b := by linarith
  rcases le_total s.a (s.b^2) with mid|long
  · exact (h.mid hd s large base mid).mono le_rfl le_rfl le_rfl (by linarith)
  let t : Size := ⟨s.b^2,s.b,s.c,s.hc,s.cb,by nlinarith⟩
  have cap : t.x ≤ s.b^2+s.b+1 := by
    apply (limits (by change 0<s.b;linarith) t.ba t.hc t.cb).2.1.trans
    change s.b^2+s.b+s.b^2/(4*s.b^2) ≤ _
    have hp : 0<s.b := by linarith
    have : s.b^2/(4*s.b^2) ≤ 1 := by rw [div_le_iff₀ (by positivity)];nlinarith
    linarith
  apply ((h.mid hd t large base le_rfl).tile (a':=s.a) long).mono le_rfl le_rfl le_rfl
  change t.x+25*D*(logb 2 (2+s.b))^2+1+(s.a-s.b^2)+1 ≤ _
  linarith [s.area]

theorem Core.dimensions (h : Core K D X) (hd : 0≤D) {A B C : ℕ}
    (pos : 0<C) (bc : C≤B) (ab : B≤A) :
    let a := Real.logb 2 A
    let b := Real.logb 2 B
    let c := Real.logb 2 C
    ∃ r : ℕ, Ranked r (multiplication K A B C) ∧
      (r:ℝ) ≤ 2^(exponent a b c + constant D X * (logb 2 (2+b))^2) := by
  have hp : 0<B := pos.trans_le bc
  have ha := hp.trans_le ab
  let s : Size := ⟨logb 2 A,logb 2 B,logb 2 C,
      logb_nonneg (by norm_num) (by exact_mod_cast pos),
      logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast bc),
      logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast ab)⟩
  have e := h.sorted hd s
  unfold Cost at e
  simp only [s,side_log pos,side_log hp,side_log ha] at e
  exact e

theorem Core.square (h : Core K D X) (hd : 0≤D) (N : ℕ) (big : 2≤N) :
    ∃ r : ℕ, Ranked r (multiplication K N N N) ∧
      (r:ℝ) ≤ (N:ℝ)^(9/4:ℝ) * 2^(constant D X * (logb 2 (2+logb 2 N))^2) := by
  let a := logb 2 N
  have hN : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have p : 0<a := Real.logb_pos (by norm_num) (by exact_mod_cast (show 1<N by omega))
  obtain ⟨r,k,e⟩ := h.dimensions hd (show 0<N by omega) le_rfl le_rfl
  have eq : exponent a a a = a*(9/4) := by
    obtain ⟨_,_,t,_⟩ := Aspect.pad p le_rfl p.le le_rfl
    rw [t,max_eq_left (Shape.threshold_bounds p p).2.1.le,square_tail p p]
    field_simp
    ring
  refine ⟨r,k,?_⟩
  rw [eq,Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_mul (by norm_num : (0:ℝ)≤2),
    show (2:ℝ)^a=N by exact Real.rpow_logb (by norm_num) (by norm_num) hN] at e
  exact e

end ThinMatmul.Border.Global
