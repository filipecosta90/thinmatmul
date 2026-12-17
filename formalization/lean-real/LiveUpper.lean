import LiveSelect

/-! The mixed-radix reader never enumerates a superpolynomial dot.
Telescope the full (uncropped) expansion through the dyadic bands. -/
namespace ThinMatmul.LiveCap
open PackedPool ThinMatmul.Dyadic
open Population (r ell)
open PackedBranch (Job Dots)
variable {s n d : ℕ} {jobs : List Job} {V : Dots} {w : PackedPool.Moves}

private theorem letter (p m : ℕ) (b : Option Bool) (le : m ≤ p) :
    width (p,b)*m ≤ p*(m+1) := by
  have : width (p,b) ≤ p+1 := by cases b with
    | none => simp [width]
    | some b => cases b <;> simp [width]
  exact (Nat.mul_le_mul_right m this).trans (by rw [Nat.mul_succ,Nat.succ_mul];omega)

private theorem line (p m : ℕ) (l : Choice) (le : m ≤ p) :
    output (batch p l)*m^l.length ≤ input (batch p l)*(m+1)^l.length := by
  induction l with
  | nil => simp [batch,output,input]
  | cons b l ih =>
    rw [List.length_cons,pow_succ',pow_succ']
    change (width (p,b)*output (batch p l))*(m*m^l.length) ≤
      (p*input (batch p l))*((m+1)*(m+1)^l.length)
    rw [mul_mul_mul_comm,mul_mul_mul_comm p]
    exact Nat.mul_le_mul (letter p m b le) ih

private theorem line_bound (p m : ℕ) (l : Choice) (le : m ≤ p) (few : l.length ≤ 2*s) :
    output (batch p l)*m^(2*s) ≤ input (batch p l)*(m+1)^(2*s) := by
  conv_lhs => rhs; rhs; rw [← Nat.add_sub_of_le few]
  conv_rhs => rhs; rhs; rw [← Nat.add_sub_of_le few]
  rw [pow_add,pow_add,← mul_assoc,← mul_assoc]
  exact Nat.mul_le_mul (line p m l le) (Nat.pow_le_pow_left (by omega) _)

private theorem pair_bound (ok : PackedPool.Trace s w) (m h : ℕ) (hm : 0 < m) (hh : 0 < h) :
    let q := (⟨m+1,h⟩ : Pair)
    output (pairHistory w q)*m^(4*s) ≤ input (pairHistory w q)*(m+1)^(4*s) := by
  let q := (⟨m+1,h⟩ : Pair)
  have valid : q.Valid := ⟨by unfold q;dsimp;omega,hh⟩
  dsimp only
  rw [pairHistory,output_append,input_append,show 4*s = 2*s+2*s by omega,
    pow_add,pow_add,mul_mul_mul_comm,mul_mul_mul_comm (input _)]
  exact Nat.mul_le_mul
    (line_bound _ m _ (by dsimp;omega) (ok q valid false).1)
    (line_bound _ m _ (by dsimp;omega) (ok q valid true).1)

private theorem bands_bound (ok : PackedPool.Trace s w) (m h k : ℕ) (hm : 0 < m) (hh : 0 < h) :
    let a := (band m h k).flatMap (pairHistory w)
    output a*m^(4*s) ≤ input a*(m+k)^(4*s) := by
  dsimp only
  induction k generalizing m with
  | zero => simp [band,output,input]
  | succ k ih =>
    rw [band,List.flatMap_cons,output_append,input_append,show m+(k+1)=m+1+k by omega]
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (show 0 < m+1 by omega) (n:=4*s))
    refine le_trans (le_of_eq ?_) ((Nat.mul_le_mul (pair_bound ok m h hm hh)
      (ih (m+1) (by omega))).trans_eq ?_) <;> ac_rfl

theorem interval_upper (ok : PackedPool.Trace s w) (l b : ℕ) :
    output (intervalHistory w l b) ≤ 2^(4*s)*input (intervalHistory w l b) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (visits_pos b l) (n:=4*s))
  exact (bands_bound ok _ _ _ (visits_pos b l) (stride_pos b l)).trans_eq
    (by rw [← two_mul,mul_pow]; unfold intervalHistory;ring)

theorem block_upper (ok : PackedPool.Trace s w) (l : ℕ) (bs : List ℕ) :
    output (blockHistory w l bs) ≤ 2^(4*s*bs.length)*input (blockHistory w l bs) := by
  induction bs with
  | nil => simp [blockHistory,output,input]
  | cons b bs ih =>
    rw [List.length_cons,Nat.mul_succ,add_comm (_*_ ) (4*s),pow_add]
    change output (intervalHistory w l b ++ blockHistory w l bs) ≤
      _ * input (intervalHistory w l b ++ blockHistory w l bs)
    rw [output_append,input_append,mul_mul_mul_comm (2^_)]
    exact Nat.mul_le_mul (interval_upper ok l b) ih

theorem pool_upper (ok : PackedPool.Trace s w) (H l v : ℕ) (bs : List (List ℕ)) (hp : 0 < H) :
    run H v (bs.map (blockHistory w l)) ≤ 2^(4*s*bs.flatten.length)*v := by
  induction bs generalizing v with
  | nil => simp [run]
  | cons b bs ih =>
    let x := blockHistory w l b
    have p : 0 < input x := (positive (block_stats ok _ _).1).1
    have step : result H v x ≤ 2^(4*s*b.length)*v := by
      unfold result crop
      apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hp p)
      refine (Nat.div_mul_le_self ..).trans ?_
      exact (Nat.mul_le_mul (Nat.sub_le H 1) (Nat.mul_le_mul_left v
        (block_upper ok l b))).trans_eq (by unfold x; ac_rfl)
    rw [List.map_cons,run,List.flatten_cons,List.length_append,Nat.mul_add,pow_add]
    exact (ih _).trans ((Nat.mul_le_mul_left _ step).trans_eq (by ac_rfl))

end ThinMatmul.LiveCap
