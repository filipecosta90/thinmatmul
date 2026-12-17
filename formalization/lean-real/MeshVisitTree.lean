import MeshEnvelope
import MeshFuel

/-! Sum tape and local charges along a bounded script. The estimate
does not require any lower bound on intermediate dimensions. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5400
namespace ThinMatmul.Aspect.Mesh
open Scale Straight WordRAM ShortListScale
variable {a b c M e : ℕ} {ad : Filtered 150001}

def stagePower (e k : ℕ) := (e+1)*8+(e+2)*k

private theorem fee_local {n d A : ℕ} {s : Size}
    (meter : Meter 150001 ad) (u : Itinerary s 150001 A n d) (h : ad u)
    (hn : 513 ≤ n) (hd : Φ n ≤ d) (he : 6000000≤e) (sm : 2^(n*d)≤M) :
    meter.localBill u h hn hd + (n*d+2)^24 ≤ (M+2)^stagePower e meter.degree := by
  have lo := fuel_degree he hn sm
  have mid : fuel 150001 n d + 2 ≤ (M+2)^(e+2) := by
    rw [pow_add]
    have t := Nat.pow_le_pow_left (Nat.le_add_left 2 M) 2
    have p := Nat.mul_le_mul_left ((M+2)^e) t
    have := Nat.pow_pos (n:=e) (show 0<M+2 by omega)
    omega
  apply (meter.bound u h hn hd).trans
  apply (Nat.pow_le_pow_left mid _).trans
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (Nat.le_add_left ..)

namespace Script

theorem visit_tree (meter : Meter 150001 ad) (he : 6000000 ≤ e)
    (size : ∀ {a b c}, ∀ p : Script 150001 ad a b c,
      (∀ j∈p.args, j≤M) → p.length ≤ 11 → p.run.P.work ≤ (M+2)^e)
    (p : Script 150001 ad a b c) (small : ∀ j∈p.args, j≤M) (len : p.length ≤ 11) :
    p.visits meter ≤ 2*p.length*(M+2)^stagePower e meter.degree := by
  let H := (M+2)^stagePower e meter.degree
  have each {a b c k} (w : Script 150001 ad a b c)
      (sm : ∀ j∈w.args, j≤M) (len : w.length ≤ 11) (prev : k ≤ (M+2)^e) :
      w.run.record k ≤ H :=
    (w.record_le sm (by omega : 20≤e) (size w sm len) prev).trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_add_right ..))
  have step {u v w x : ℕ} (l : u ≤ 2*x*H) (m : v ≤ H) (r : w ≤ H) :
      u + v + w ≤ 2*(x+1)*H := by
    rw [Nat.mul_add,Nat.mul_one,Nat.add_mul];omega
  induction p with
  | direct a b c =>
    have b := each (.direct a b c) small len (Nat.zero_le _)
    simpa only [visits,run,length,Nat.zero_add,Nat.mul_one] using
      step (x:=0) (Nat.zero_le _) (Nat.zero_le _) b
  | @tile a b c d e' f i j k p hd hf x y z ih =>
    have sm : ∀ j∈p.args,j≤M := by
      rw [args] at small
      exact fun j h => small j (List.mem_append_right _ h)
    have l : p.length≤11 := (Nat.le_succ _).trans len
    have q := each (p.tile hd hf x y z) small len (size p sm l)
    simpa only [visits,run,length,Nat.add_zero] using step (ih sm l) (Nat.zero_le _) q
  | @orient a b c i j k p σ ih =>
    have sm : ∀ j∈p.args,j≤M := by
      rw [args] at small
      exact fun j h => small j (List.mem_append_right _ h)
    have l : p.length≤11 := (Nat.le_succ _).trans len
    have q := each (p.orient σ) small len (size p sm l)
    simpa only [visits,run,length,Nat.add_zero] using step (ih sm l) (Nat.zero_le _) q
  | @batch a b c n d B s p ha hb hc u ok hn hd ih =>
    have sm : ∀ j∈p.args,j≤M := by
      rw [args] at small
      exact fun j h => small j (List.mem_append_right _ h)
    have l : p.length≤11 := (Nat.le_succ _).trans len
    have r : 2^(n*d) ≤ M := small _ (by simp [args])
    have q := each (p.batch ha hb hc u ok hn hd) small len
      (max_le (size p sm l) (fuel_degree he hn r))
    simpa only [visits,run,length] using
      step (ih sm l) (fee_local meter u ok hn hd he r) q

theorem candidates_by_length (p : Script 150001 ad a b c) (small : ∀ j∈p.args, j≤M) :
    p.candidates ≤ (M+2)^(83*p.length) := by
  have inc (m : ℕ) : (M+2)^(83*m) ≤ (M+2)^(83*(m+1)) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  induction p with
  | direct a b c => rw [candidates]; exact Nat.pow_pos (by omega)
  | tile p hd hf x y z ih =>
    rw [args] at small
    exact (ih fun j h => small j (List.mem_append_right _ h)).trans (inc _)
  | orient p σ ih =>
    rw [args] at small
    exact (ih fun j h => small j (List.mem_append_right _ h)).trans (inc _)
  | @batch a b c n d B s p ha hb hc u ok hn hd ih =>
    rw [args] at small
    have r : 2^(n*d) ≤ M := small _ (by simp)
    have cap : 2^d ≤ M+2 :=
      (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_mul_of_pos_left d (by omega : 0<n))).trans
        (r.trans (Nat.le_add_right _ _))
    rw [candidates,length,Nat.mul_add,Nat.mul_one,pow_add,Nat.mul_comm 83 d,pow_mul]
    exact Nat.mul_le_mul (ih fun j h => small j (List.mem_append_right _ h))
      (Nat.pow_le_pow_left cap _)

end Script
end ThinMatmul.Aspect.Mesh
