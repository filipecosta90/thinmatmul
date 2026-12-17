import GlobalBorderPayment
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4800
noncomputable section
namespace ThinMatmul.Border.Global
universe u
open Real Aspect Filter
variable {K : Type u} [Field K] {c x y s n k ℓ d j t : ℕ} {C : ℝ} {z : Fin 3 → ℝ}
    {l : List ℕ}


def Play (K : Type u) [Field K] (c : ℕ) (C : ℝ) (ℓ : ℕ) (z : Fin 3 → ℝ) :=
  ∀ {s n d : ℕ} {l : List ℕ}, Account z C c ℓ s n d l → ∀ w, n ≤ w →
    Deg (source (diag K 1) (dots c ℓ s d z) (balance (w+n) d))
      (source (diag K 1) (dots c ℓ (s+n) (d-price c ℓ l.length) z)
        (balance w (d-price c ℓ l.length)))

def Goal (K : Type u) [Field K] (z : Fin 3 → ℝ) (x : ℕ) :=
  multiplication K (Aspect.side (gain z 1*x)) (Aspect.side (gain z 2*x)) (Aspect.side (gain z 0*x))

theorem finish (K : Type u) [Field K] (hz : Refresh.Valid z)
    (w : ℕ) (small : w ≤ wallet c ℓ) (size : s+w=x) (d : ℕ) :
    Deg (source (diag K 1) (dots c ℓ s d z) (balance w d)) (Goal K z x) := by
  have cut (i : Fin 3) : Aspect.side (gain z i*x) ≤ dots c ℓ s d z i := by
    apply side_mono
    unfold exponentAt
    rw [← size,Nat.cast_add]
    have e : gain z i*w ≤ (wallet c ℓ:ℝ) :=
      (mul_le_of_le_one_left (by positivity) (gain_range hz i).2).trans (by exact_mod_cast small)
    linarith only [e,Nat.cast_nonneg (α:=ℝ) d]
  exact (scalar_end K _ (n:=balance w d) (Nat.two_pow_pos _)).trans
    (crop K (cut 1) (cut 2) (cut 0))

theorem affordable (p : 1≤c) {b q : ℕ} (h : 1≤ℓ) (k : ℓ ≤ b)
    (calls : q ≤ divisor c*b) : price c ℓ q ≤ toll c*b := by
  obtain ⟨_,e,f,_,_⟩ := rates p
  have e₁ : 100*ℓ ≤ 100*(divisor c*b) :=
    Nat.mul_le_mul_left _ (k.trans (Nat.le_mul_of_pos_left _ (p.trans (e.trans f))))
  have e₂ := Nat.mul_le_mul (e.trans f) k
  have e₃ := Nat.mul_pos (p.trans (e.trans f)) (h.trans k)
  rw [price,Nat.add_mul,toll,Nat.mul_assoc 128]
  omega

variable (cover : C ≤ c) (rate : 1≤C) (bits : 8 ≤ ℓ) (cap : stop c ≤ 2^ℓ)
    (hz : Refresh.Valid z) (step : Play K c C ℓ z)

include cover rate bits cap hz step in
theorem tail (x : ℕ) (size : x ≤ 2^ℓ) (k : ℕ)
    (s w d : ℕ) (eq : s+w=x) (later : w/2 ≤ s) (fuel : w ≤ 2^k)
    (lo : toll c*ℓ*k ≤ d) (hi : d ≤ reserve c ℓ) :
    Deg (source (diag K 1) (dots c ℓ s d z) (balance w d)) (Goal K z x) := by
  have cp := cpos rate cover
  have high := rates cp
  have pos : 0 < divisor c*ℓ := Nat.mul_pos (by omega) (by omega)
  induction k generalizing s w d with
  | zero =>
    simp only [pow_zero] at fuel
    have r : 0<wallet c ℓ := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    exact finish K hz w (by omega) eq d
  | succ k ih =>
    let n := w/2
    let w' := w-n
    by_cases paid : stop c*ℓ^2 ≤ n
    · obtain ⟨l,cost,calls⟩ := groups (divisor c*ℓ) s n 1 pos (by rw [pow_one]; unfold n;omega)
      rw [Nat.mul_one] at calls
      have pay := affordable cp (by omega) le_rfl calls
      rw [Nat.mul_succ] at lo
      have ac : Account z C c ℓ s n d l := {
        rate := rate, cover := cover,bits := bits,steady := cap,valid := hz
        time := by unfold n; omega
        enough := paid,rich := by omega,finite := hi,lengths := cost
        calls := calls.trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) ℓ)) }
      have a := step ac w' (by unfold w' n;omega)
      rw [show w'+n=w by unfold w' n;omega] at a
      apply a.trans
      refine ih _ _ _ ?_ ?_ ?_ ?_ ?_
      · unfold w' n;omega
      · unfold w' n;omega
      · rw [pow_succ] at fuel;unfold w' n;omega
      · omega
      · omega
    · exact finish K hz w (by rw [wallet,Nat.mul_assoc]; unfold n at paid;omega) eq d

include cover rate bits cap hz step in
theorem all (x : ℕ) (size : x < 2^ℓ) :
    Deg (source (diag K 1) (dots c ℓ 0 (reserve c ℓ) z) (balance x (reserve c ℓ)))
      (Goal K z x) := by
  have cp := cpos rate cover
  have high := rates cp
  have pos : 0 < divisor c*ℓ := Nat.mul_pos (by omega) (by omega)
  let n := x/2
  let w := x-n
  by_cases paid : stop c*ℓ^2 ≤ n
  · obtain ⟨l,cost,calls⟩ := groups (divisor c*ℓ) 0 n ℓ pos (by simp only [add_zero,zero_add,mul_one]; unfold n; omega)
    rw [Nat.mul_assoc,←sq] at calls
    have pay := affordable cp (by omega) (Nat.le_self_pow (by decide) ℓ) calls
    have rem : reserve c ℓ = 2*(toll c*ℓ^2) := by unfold reserve; ring
    have ac : Account z C c ℓ 0 n (reserve c ℓ) l :=
      ⟨rate,cover,bits,cap,hz,by unfold n;omega,paid,by omega,le_rfl,cost,calls⟩
    have a := step ac w (by unfold w n;omega)
    rw [show w+n=x by unfold w n;omega] at a
    apply a.trans
    exact tail cover rate bits cap hz step x size.le ℓ _ _ _
      (by unfold w n;omega) (by unfold w n;omega)
      (by unfold w n;omega) (by rw [Nat.mul_assoc,←sq];omega) (Nat.sub_le _ _)
  · exact finish K hz x (by rw [wallet,Nat.mul_assoc];unfold n at paid;omega) (by omega) _

end ThinMatmul.Border.Global
