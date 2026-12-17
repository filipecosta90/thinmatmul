import MeshFuel
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5400
namespace ThinMatmul.Aspect.Mesh
open Scale Straight WordRAM ShortListScale
open Population (ell r)
variable {n d M a b c : ℕ} {ad : Filtered 150001}

variable {K e f : ℕ}

private theorem next_cost (x : ℕ) (hx : 2≤x)
    (exp : e+1≤K) (w : M≤2*x^e*x^(K*n)) :
    M ≤ x^(K*(n+1)) := by
  rw [Nat.mul_succ,pow_add,mul_comm _ (x^K)]
  have pos : 0<x := by omega
  exact w.trans (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ hx).trans
    (by rw [← pow_succ']; exact Nat.pow_le_pow_right pos exp)))

theorem seed_direct (h : 6≤K) (ha : a≤M) (hb : b≤M) (hc : c≤M) :
    2*(a*c*b) ≤ (M+2)^K := by
  refine le_trans ?_ (Nat.pow_le_pow_right (by omega : 0<M+2) h)
  have q := Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.mul_le_mul ha hc) hb)
  refine q.trans ?_
  calc
    _ ≤ (M+2)*((M+2)*(M+2)*(M+2)) := by gcongr <;> omega
    _ = (M+2)^4 := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)

theorem seed_tile (h : 6≤K) (z : ℕ) (u : z≤(M+2)^(K*n))
    (ha : a≤M) (hb : b≤M) (hc : c≤M) (hd : d≤M) (hf : f≤M) :
    (a*c*b)*(z+d*f) ≤ (M+2)^(K*(n+1)) := by
  let x := M+2
  have step : 2≤x := by unfold x; omega
  have p : 0<x := by omega
  have sm : M ≤ x := by unfold x;omega
  have a' : a*c*b ≤ x^3 := by
    rw [pow_succ x 2,pow_two]; exact Nat.mul_le_mul (Nat.mul_le_mul (ha.trans sm) (hc.trans sm)) (hb.trans sm)
  have f' : d*f ≤ x^2 := by rw [pow_two];exact Nat.mul_le_mul (hd.trans sm) (hf.trans sm)
  have t₁ : z ≤ x^2*x^(K*n) := u.trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos p))
  have t₂ : d*f ≤ x^2*x^(K*n) := f'.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos p))
  apply next_cost (e:=5) x step h
  refine (Nat.mul_le_mul a' (Nat.add_le_add t₁ t₂)).trans_eq ?_
  ring

theorem seed_orient (h : 6≤K) (z : ℕ) (u : z≤(M+2)^(K*n))
    (ha : a≤M) (hc : c≤M) :
    a*c+2*z ≤ (M+2)^(K*(n+1)) := by
  let x := M+2
  have step : 2≤x := by unfold x;omega
  have sq : 2≤x^2 := step.trans (le_self_pow₀ (by omega) (by decide))
  have sm : M≤x := by unfold x;omega
  have q : a*c ≤ x^2 := by rw [pow_two];exact Nat.mul_le_mul (ha.trans sm) (hc.trans sm)
  apply next_cost (e:=2) x step (by omega)
  rw [mul_assoc,two_mul (x^2*x^(K*n))]
  exact Nat.add_le_add (q.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega : 0 < x))))
    (Nat.mul_le_mul sq u)

theorem seed_batch (h : 4≤K) (z : ℕ) (u : z≤(M+2)^(K*n))
    (ha : a≤M) (hb : b≤M) (hc : c≤M)
    (hd : d ≤ z) (hf : f≤(M+2)^(K-1)) :
    (a*b+b*c+a*c)*z+d*f ≤ (M+2)^(K*(n+1)) := by
  let x := M+2
  have step : 2≤x := by unfold x;omega
  have sm : M≤x := by unfold x;omega
  have q : a*b+b*c+a*c ≤ x^(K-1) := by
    have r := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul ha hb)
      (Nat.mul_le_mul hb hc)) (Nat.mul_le_mul ha hc)
    refine r.trans (le_trans ?_ (Nat.pow_le_pow_right (by omega) (show 3≤K-1 by omega)))
    unfold x
    nlinarith [Nat.zero_le (M^3)]
  apply next_cost (e:=K-1) x step (by omega)
  rw [mul_assoc,two_mul,mul_comm d]
  exact Nat.add_le_add (Nat.mul_le_mul q u) (Nat.mul_le_mul hf (hd.trans u))

end ThinMatmul.Aspect.Mesh
