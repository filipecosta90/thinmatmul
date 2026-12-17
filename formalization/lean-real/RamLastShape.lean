import RamLast
import RamDeadline
/-! Transpose the scalar template before powering. The equivalent
numeric program can be retrieved by the same finite search. -/
namespace ThinMatmul.WordRAM
open Real Filter Straight
open PackedRam (width lanes lanes_pos blocks)
noncomputable section
namespace Last
variable {R δ ρ ε y γ X : ℝ} {n m t h C : ℕ}

theorem charge (w : Window n 1 ((1/2-γ)/4) n n h)
    (γ₀ : γ < 1/2) (hm : 0 < m) (bound : (m:ℝ) ≤ (n:ℝ)^γ) :
    m*h*h ≤ n := by
  have hp : 0 < n := w.hh.trans_le w.long
  have h₀ := w.hh
  have high : logb 2 m ≤ γ*logb 2 n := by
    have e := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) bound
    rwa [logb_rpow_eq_mul_logb_of_pos (by positivity)] at e
  rw [← lg_le (by positivity) hp,lg_mul (by positivity) h₀,lg_mul hm h₀]
  unfold lg
  have r := w.tiny
  have pos := Real.logb_pos (by norm_num : (1:ℝ)<2) w.hn
  linarith only [high,r,mul_lt_mul_of_pos_right γ₀ pos,pos]

theorem issued {U : Type} [AddCommGroup U] {l : List (Digit U)}
    (F : Factors δ R) (s : ThinShape δ ρ ε y n m n h t)
    (n₀ : 0 < n) (m₀ : 0 < m)
    (hh : 0 < h) (budget : 2^(16*h) ≤ n*n) (long : h ≤ n) (few : m*h*h ≤ n)
    (hs : 0 < lengthBits 0 l) (size : lengthBits 0 l ≤ C*h) (ok : Valid l) (Z : ℕ) :
    let D := 1 + 3*factorCost R (ε/4)
    ∃ a b c : ℕ, ∃ P : Program, generate a c b (D*(a*c)) = some P ∧
      ∀ z ≤ Z*(a*c)^t, Runs l P C h a b c t n m z
        (rateLast t C D Z * blocks (n*n*lengthBits 0 l) h) := by
  intro D
  obtain ⟨a,b,c,ra,rb,rc,ha,hc,side,Q,good,work⟩ := F _ _ _ _ _ _ _ _ s n₀ m₀ n₀
    (lanes h (lengthBits 0 l)) (lanes_pos _ _) (small_groups hh _)
  have hb : 0 < b := by
    by_contra! bad
    have := m₀.trans_le rb.1
    rw [show b = 0 by omega,zero_pow s.power.ne'] at this
    contradiction
  obtain ⟨P,valid,_,le⟩ := Bilinear.transpose good
  have bound : P.work ≤ D*(a*c) := by
    unfold D
    rw [add_mul,one_mul,mul_assoc]
    omega
  obtain ⟨_,P',hit,rfl,ok',_,cost⟩ := generate_ok bound valid
  have e : P'.work ≤ D*(a*c) := by rw [machine,work_lower] at cost;exact cost
  have bnd : area a b c ≤ D*(a*c) := by unfold D; rw [add_mul,one_mul,mul_assoc];omega
  exact ⟨a,b,c,machine P',hit,fun z hz =>
    from_factor hh budget long few hs size ok ha hb hc ra rc rb.1 P' ok' bnd e hz⟩

theorem shapes (hg : 0 ≤ γ) (gap : γ < 1/2) (ht : 0 < t) :
    ∃ δ ρ ε : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧
      ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 0 < m → (m:ℝ) ≤ (n:ℝ)^γ →
      let h := cut 1 n
      0 < n ∧ Window n 1 ((1/2-γ)/4) n n h ∧ m*h*h ≤ n ∧
        ∃ y : ℝ, ThinShape δ ρ ε y n m n h t := by
  obtain ⟨δ,ρ,ε,hδ,small,_,grow⟩ := eventual_thin (A:=1) (B:=1)
    (by norm_num) (by norm_num) hg (by norm_num;exact gap) ht
  refine ⟨δ,ρ,ε,hδ,small,?_⟩
  filter_upwards [grow] with n large
  intro m hm fit h
  have e := large m hm fit
  simp only [Real.rpow_one,Nat.ceil_natCast,one_mul,one_add_one_eq_two] at e
  obtain ⟨hn,_,_,_,w,r⟩ := e
  exact ⟨hn,w,charge w gap hm fit,r⟩

end Last
end
end ThinMatmul.WordRAM
