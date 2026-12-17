import RunTicket
import ThinMatmul.SingleRunSpare

/-!
# Preserving the area on the first leg

The two reader columns contain more digits than the history counts
alone require. Charge their entire lengths against the price of
the group before estimating the losses. The small remaining price
depends on the number of batches, even for a very wide group.
-/
namespace ThinMatmul.RunLoans
open Real SingleRun
open Population (r ell ell_pos)
open PackedHistory (Batch)
open PackedRestriction (Dimensions wireCount)
open PackedBranch (volume)
noncomputable section
variable {n s d c I : ℕ} {l : List Batch}

def long (n : ℕ) (l : List Batch) : Dimensions :=
  fun i => if i = 0 then left n l i else right n l i

def charged (n : ℕ) (l : List Batch) := PackedReserve.reserve n (out n l)

private theorem product (P : Dimensions) (c : ℕ) :
    wireCount P c = volume c P 0 * volume c P 1 * volume c P 2 := by
  simp only [PackedBranch.volume_eq,wireCount]

private theorem scaled_volume (n : ℕ) (l : List Batch) (hn : 0 < n) (i : Fin 3) (c : ℕ) :
    ((n^20)^2)^c * volume c (charged n l) i ≤
      ((n^20+1)^2)^c * volume c (long n l) i := by
  induction c with
  | zero => simp [PackedBranch.volume_eq]
  | succ c ih =>
    have high : long n l i c = max (left n l i c) (right n l i c) := by
      have h := larger n l i c
      rw [long]
      split
      next hi => rw [ite_eq_left hi] at h; exact (max_eq_left h).symm
      next hi => rw [ite_eq_right hi] at h; exact (max_eq_right h).symm
    have step := reserve_relative hn l i c
    rw [← high,Nat.mul_comm _ ((n^20)^2)] at step
    rw [pow_succ _ c,pow_succ _ c,product_succ,product_succ,
      mul_mul_mul_comm,mul_mul_mul_comm _ ((n^20+1)^2)]
    exact Nat.mul_le_mul ih step

private theorem scaled (hn : 0 < n) (l : List Batch) (c : ℕ) :
    (n^20)^(6*c) * wireCount (charged n l) c ≤
      (n^20+1)^(6*c) * wireCount (long n l) c := by
  have identity (u x y z : ℕ) :
      u^(6*c) * (x*y*z) = ((u^2)^c*x)*((u^2)^c*y)*((u^2)^c*z) := by
    rw [show 6*c = 2*c+2*c+2*c by omega,pow_add,pow_add,pow_mul]
    ac_rfl
  have h := scaled_volume n l hn
  rw [product,product,identity,identity]
  exact Nat.mul_le_mul (Nat.mul_le_mul (h 0 c) (h 1 c)) (h 2 c)

private theorem ratio (hn : 257 ≤ n) (hc : c ≤ 2*n^5) :
    (n^20+1)^(6*c) ≤ 2*(n^20)^(6*c) := by
  have hu : 257 ≤ n^5 := hn.trans (Nat.le_self_pow (by decide) _)
  have hu' : 2 ≤ n^10 := (show 2 ≤ n by omega).trans (Nat.le_self_pow (by decide) _)
  have hc' : 6*c ≤ n^10 := by
    rw [show 10 = 5+5 by decide,pow_add]
    exact Nat.le_trans (by omega : 6*c ≤ 12*n^5) (Nat.mul_le_mul_right _ (by omega))
  have h := BlockVariance.ratio _ hu' hc' (show n^10*n^10 ≤ n^20 by rw [← pow_add])
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < n^10)
  rw [← mul_assoc]
  exact h.trans (Nat.mul_le_mul_right _ (by omega))

theorem wire_price (hn : 257 ≤ n) (l : List Batch) (hc : c ≤ 2*n^5) :
    wireCount (charged n l) c ≤ 2*wireCount (long n l) c := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (Nat.pow_pos (n:=20) (by omega : 0 < n)) (n:=6*c))
  refine (scaled (by omega : 0 < n) l c).trans ?_
  rw [← mul_assoc,mul_comm ((n^20)^(6*c))]
  exact Nat.mul_le_mul_right _ (ratio hn hc)

theorem rank_partition (l : List Batch) :
    ranks l = ranks (held 0 l)*ranks (held 1 l)*ranks (held 2 l) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [show ranks (b::l) = b.M*ranks l by rfl,ih]
    have e : b.held = 0 ∨ b.held = 1 ∨ b.held = 2 := by omega
    rcases e with e|e|e <;> simp [held,e,ranks] <;> ac_rfl

private theorem count_bound (n : ℕ) (l : List Batch) (h : admissible n l) :
    let c := columns (radix n) l
    wireCount (long n l) c ≤
      2^((8+40*ell n)*l.length) * ranks (held 0 l) * dot n l 1 * dot n l 2 := by
  intro c
  rw [product]
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  change volume c (left n l) 0 ≤ _
  rw [volume_left (columns_spec.mpr le_rfl)]
  have bound := capacity_all (n:=n) (l:=held 0 l) (fun b hb => h b (List.mem_filter.mp hb).1)
  exact bound.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ (List.length_filter_le _ _))))

private theorem tags (n : ℕ) : (8*(radix n)^4)^3 = 2^((3+40*ell n*4)*3) := by
  unfold radix
  rw [Nat.pow_mul 2 (3+40*ell n*4),Nat.pow_add,Nat.pow_mul 2 (40*ell n)]

theorem price_X (hn : 257 ≤ n) (h : ∀ b ∈ l, b.s ≤ 2*n^5) :
    price n l ≤ 2^(537*(l.length*ell n)+1) * ranks (held 0 l) * dot n l 1 * dot n l 2 := by
  have hc : columns (radix n) l ≤ 2*n^5 := columns_spec.mp
    (fun b hb => (PackedHistory.width_spec (radix_size n).1 b).1.trans (h b hb))
  have cap := count_bound n l (fun b hb => (h b hb).trans (radix_size n).2)
  have price := (wire_price hn l hc).trans (Nat.mul_le_mul_left _ cap)
  apply Nat.le_trans (PackedRestriction.budget_bound (radix_size n).1 _ _ _)
  rw [tags,← pow_mul]
  apply Nat.le_trans (Nat.mul_le_mul_left _ price)
  have ex : ((3+40*ell n*4)*3)*l.length + (8+40*ell n)*l.length ≤ 537*(l.length*ell n) := by
    rw [← add_mul,mul_comm l.length]
    have hp := ell_pos n
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have aux (a b c u v w : ℕ) (e : a+b ≤ c) :
      2^a * (2*(2^b*u*v*w)) ≤ 2^(c+1)*u*v*w := by
    rw [pow_succ']
    refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) e)))))
    rw [pow_add]
    exact le_of_eq (by ac_rfl)
  exact aux _ _ _ _ _ _ ex

/-- The two long reader dots are on the receiving side. This places
their full lengths in the same inequality as the copy division. -/
theorem issued_X (hn : 257 ≤ n) (h : ∀ b ∈ l, b.s ≤ 2*n^5) (fit : price n l ≤ I) :
    I * ranks (held 1 l) * ranks (held 2 l) ≤
      2^(537*(l.length*ell n)+2) * issued n I l * dot n l 1 * dot n l 2 := by
  have q := Nat.div_pos fit (price_positive n l)
  have e : I ≤ 2*price n l*(I/price n l) := by
    have := Nat.div_add_mod I (price n l)
    have := Nat.mod_lt I (price_positive n l)
    have := Nat.le_mul_of_pos_right (price n l) q
    rw [mul_assoc]
    omega
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (e.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (price_X hn h))))))
  rw [issued,rank_partition l,show 537*(l.length*ell n)+2 = 537*(l.length*ell n)+1+1 by omega,
    pow_succ' _ (537*(l.length*ell n)+1)]
  exact le_of_eq ((fun (a b c u v w x : ℕ) =>
    (show 2*(a*b*u*v)*w*c*x = 2*a*(b*c*x*w)*u*v by ac_rfl)) _ _ _ _ _ _ _)

def offset (n : ℕ) (i : Fin 3) (l : List Batch) :=
  log (dot n l i:ℝ) - log (ranks (held i l):ℝ)

private theorem price_logs {a b c e x y k : ℕ} (pa : 0 < a) (pb : 0 < b)
    (pc : 0 < c) (pe : 0 < e) (px : 0 < x) (py : 0 < y)
    (h : a*b*c ≤ 2^k*e*x*y) :
    log (a:ℝ) ≤ log (e:ℝ) + (log (x:ℝ)-log (b:ℝ)) + (log (y:ℝ)-log (c:ℝ)) + k := by
  have bound := log_le_log (show (0:ℝ) < (a:ℝ)*b*c by positivity)
    (by exact_mod_cast h : (a:ℝ)*b*c ≤ 2^k*(e:ℝ)*x*y)
  repeat rw [log_mul (by positivity) (by positivity)] at bound
  rw [log_pow] at bound
  have lg : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [bound,mul_le_mul_of_nonneg_left lg (Nat.cast_nonneg (α:=ℝ) k)]

theorem issued_log (hn : 257 ≤ n) (h : ∀ b ∈ l, b.s ≤ 2*n^5) (fit : price n l ≤ I) :
    0 < issued n I l ∧
    log (I:ℝ) ≤ log (issued n I l:ℝ) + offset n 1 l + offset n 2 l +
      (537*((l.length:ℝ)*ell n)+2) := by
  have ok : 0 < issued n I l := Nat.mul_pos (ranks_pos _) (Nat.div_pos fit (price_positive _ _))
  refine ⟨ok,?_⟩
  have bound := price_logs ((price_positive _ _).trans_le fit) (ranks_pos (held 1 l))
    (ranks_pos (held 2 l)) ok (dot_pos _ _ _) (dot_pos _ _ _) (issued_X hn h fit)
  push_cast at bound
  exact bound

variable {bands : List ℕ} {V X Y : ℕ}

theorem receive_log (T : Trace s n 0) (i : Fin 3) (hn : 257 ≤ n)
    (roots : 0 < s) (hs : s ≤ 2*n^5) (mem : bands ∈ mesh n) (fit : size 29 n s ≤ V) :
    let W := step (size 29 n s) V (receipt T i bands)
    0 < W ∧ log (V:ℝ) + ZeroTilt.paid T i bands + offset n i (T.group bands) ≤
      log (W:ℝ) + (7*(ell n:ℝ)*(T.group bands).length + 2*bands.length+3) := by
  have h := step_log (receipt T i bands) (by unfold size; positivity) fit
  refine ⟨h.1,?_⟩
  have floor : log (V:ℝ) + (log ((receipt T i bands).returned:ℝ) - log (size 29 n s:ℝ)) ≤
      log (step (size 29 n s) V (receipt T i bands):ℝ) + 1 := by
    let g := receipt T i bands
    let L := size 29 n s
    have lp : 0 < L := Nat.two_pow_pos _
    have q : 0 < V/L := Nat.div_pos fit lp
    have b : V ≤ 2*(L*(V/L)) := by
      have := Nat.div_add_mod V L
      have := Nat.mod_lt V lp
      have := Nat.le_mul_of_pos_right L q
      omega
    have p := lp.trans_le fit
    have low := log_le_log (by positivity : (0:ℝ) < V)
      (by exact_mod_cast b : (V:ℝ) ≤ 2*((L:ℝ)*((V/L:ℕ):ℝ)))
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at low
    change log (V:ℝ) + (log (g.returned:ℝ) - log (L:ℝ)) ≤ log (step L V g:ℝ) + 1
    have := g.positive
    rw [step,Nat.cast_mul,log_mul (by positivity) (by positivity)]
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  obtain ⟨p,e⟩ := settle_log T i hn roots mem
  have dp := dot_pos n (T.group bands) i
  rw [receipt_return T i hn roots mem,Nat.cast_mul,log_mul (by positivity) (by positivity)] at floor
  have eq : ((blocks T i bands).map Pool.credit).sum +
      log (ranks (held i (T.group bands)):ℝ) =
      ZeroTilt.paid T i bands - ZeroTilt.debt T i bands :=
    ZeroTilt.pooled_group T i bands (ZeroTilt.moves T i)
      (fun q h j => (ZeroTilt.prescribed T i q h j).2.2)
  have de := (ZeroTilt.debt_bound T i bands (by omega) hs).2
  have lg : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have pay := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lg
    (show 0 ≤ 7*(ell n:ℝ) by positivity)) (Nat.cast_nonneg (α:=ℝ) (T.group bands).length)
  unfold offset
  linarith only [floor,(abs_le.mp e).1,eq,de,pay]

def areaCharge (T : Trace s n 0) (bands : List ℕ) :=
  551*((T.group bands).length*ell n) + 4*bands.length + 8

def area (I X Y : ℕ) := log (I:ℝ) + log (X:ℝ) + log (Y:ℝ)

theorem group_area (T : Trace s n 0) (hn : 257 ≤ n) (roots : 0 < s) (hs : s ≤ 2*n^5)
    (mem : bands ∈ mesh n) (fit : price n (T.group bands) ≤ I)
    (x : size 29 n s ≤ X) (y : size 29 n s ≤ Y) :
    let J := issued n I (T.group bands)
    let U := step (size 29 n s) X (receipt T 1 bands)
    let V := step (size 29 n s) Y (receipt T 2 bands)
    0 < J ∧ 0 < U ∧ 0 < V ∧
    area I X Y + ZeroTilt.paid T 1 bands + ZeroTilt.paid T 2 bands ≤
      area J U V + (areaCharge T bands:ℝ) := by
  have small : ∀ b ∈ T.group bands, b.s ≤ 2*n^5 := by
    intro b hb
    obtain ⟨_,_,h⟩ := List.mem_flatMap.mp hb
    exact (T.interval_width (by omega) (by simp) hs h).1.trans hs
  obtain ⟨pj,hi⟩ := issued_log hn small fit
  obtain ⟨pu,hx⟩ := receive_log T 1 hn roots hs mem x
  obtain ⟨pv,hy⟩ := receive_log T 2 hn roots hs mem y
  refine ⟨pj,pu,pv,?_⟩
  unfold area areaCharge
  push_cast
  linarith only [hi,hx,hy]

theorem partial_area (T : Trace s n 0) (hn : 257 ≤ n) (roots : 0 < s) (hs : s ≤ 2*n^5)
    (gs : List (List ℕ)) (mem : ∀ b ∈ gs, b ∈ mesh n) (fit : ready n I (gs.map T.group))
    (x : funded (size 29 n s) X (gs.map (receipt T 1)))
    (y : funded (size 29 n s) Y (gs.map (receipt T 2))) :
    area I X Y + (gs.map (ZeroTilt.paid T 1)).sum + (gs.map (ZeroTilt.paid T 2)).sum ≤
      area (run n I (gs.map T.group)) (close (size 29 n s) X (gs.map (receipt T 1)))
        (close (size 29 n s) Y (gs.map (receipt T 2))) + ((gs.map (areaCharge T)).sum:ℝ) := by
  induction gs generalizing I X Y with
  | nil => simp [run,close]
  | cons bands gs ih =>
    have before := (group_area T hn roots hs (mem _ List.mem_cons_self) fit.1 x.1 y.1).2.2.2
    have after := ih (fun _ h => mem _ (List.mem_cons_of_mem _ h)) fit.2 x.2 y.2
    simp only [List.map_cons,List.sum_cons,run,close,Nat.cast_add]
    linarith only [before,after]

private theorem all_charges (T : Trace s n 0) (gs : List (List ℕ)) :
    (gs.map (areaCharge T)).sum =
      551*(moves (gs.map T.group)*ell n) + 4*gs.flatten.length + 8*gs.length := by
  induction gs with
  | nil => simp [moves]
  | cons b gs ih =>
    rw [List.map_cons,List.sum_cons,ih]
    simp only [areaCharge,moves,List.map_cons,List.flatten_cons,List.length_append,List.length_cons]
    ring

theorem area_price (T : Trace s n 0) (hn : 257 ≤ n) (hs : s ≤ 2*n^5) :
    ((mesh n).reverse.map (areaCharge T)).sum ≤ 3330*(n*r n*ell n) := by
  obtain ⟨_,moves,_,num⟩ := T.aggregate hn (by simp) hs
  have hp := (Population.mesh_size hn).1
  have len : (mesh n).reverse.flatten.length = n := by
    rw [List.length_flatten,List.map_reverse,List.sum_reverse,← List.length_flatten,
      mesh,BlockVariance.groups_flat (Nat.mul_pos hp (ell_pos _)),List.length_range]
  have room : n ≤ n*r n*ell n := (Nat.le_mul_of_pos_right _ hp).trans
    (Nat.le_mul_of_pos_right _ (ell_pos _))
  have count := Nat.mul_le_mul_right (ell n) moves
  rw [Nat.mul_left_comm n 6,Nat.mul_assoc 6] at count
  rw [all_charges,len,← List.length_map (f:=T.group) (as:=(mesh n).reverse)]
  change 551*(SingleRun.moves T.lists*ell n) + 4*n + 8*T.lists.length ≤ _
  omega

theorem run_area (T : Trace s n 0) (hn : 257 ≤ n) (roots : 0 < s) (hs : s ≤ 2*n^5)
    (fit : ready n I T.lists) (x : funded (size 29 n s) X (receipts T 1))
    (y : funded (size 29 n s) Y (receipts T 2)) :
    area I X Y + ActualGains.onTrace 1 T + ActualGains.onTrace 2 T ≤
      area (run n I T.lists) (close (size 29 n s) X (receipts T 1))
        (close (size 29 n s) Y (receipts T 2)) + 3330*((n:ℝ)*r n*ell n) := by
  have bill : ((((mesh n).reverse.map (areaCharge T)).sum:ℕ):ℝ) ≤ 3330*((n:ℝ)*r n*ell n) := by
    exact_mod_cast area_price T hn hs
  have b := partial_area T hn roots hs (mesh n).reverse (fun _ h => List.mem_reverse.mp h) fit x y
  rw [ZeroTilt.sum_paid T 1 hn,ZeroTilt.sum_paid T 2 hn] at b
  exact b.trans (add_le_add_right bill _)

end
end ThinMatmul.RunLoans
