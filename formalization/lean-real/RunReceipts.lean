import RunLoans
import ZeroTiltPool

/-!
# Group receipts from the packed columns and the pooled blocks

Each pair receives the product of the right convolution lengths in
the columns belonging to its held leg. Only that leg's ranks enter
the comparison. The block calculation uses the actual integer crops.
-/
namespace ThinMatmul.RunLoans
open Real SingleRun
open Population (r ell ell_pos)
open PackedHistory (Batch width)
open PackedBranch (volume)
open PackedRestriction (Dimensions Wide)
noncomputable section
variable {μ : ℕ}
variable {n d s c H B V : ℕ} {l : List Batch} {i : Fin 3}

instance zeroTiltBound (n : ℕ) : Fact (0^2 ≤ n) := ⟨by simp⟩

def held (i : Fin 3) (l : List Batch) := l.filter fun b => decide (b.held = i)

theorem product_succ (P : Dimensions) (i : Fin 3) (c : ℕ) :
    volume (c+1) P i = volume c P i * P i c := by
  simp only [PackedBranch.volume_eq,List.range_succ,List.map_append,List.prod_append,
    List.map_singleton,List.prod_singleton]

theorem volume_pos {P : Dimensions} (h : ∀ j, 0 < P i j) (c : ℕ) : 0 < volume c P i := by
  induction c with
  | zero => simp [PackedBranch.volume_eq]
  | succ c ih => rw [product_succ]; exact Nat.mul_pos ih (h c)

theorem volume_le {P Q : Dimensions} {t : ℕ}
    (h : ∀ j, P i j ≤ t * Q i j) (c : ℕ) :
    volume c P i ≤ t^c * volume c Q i := by
  induction c with
  | zero => simp [PackedBranch.volume_eq]
  | succ c ih =>
    rw [product_succ,product_succ,pow_succ]
    exact (Nat.mul_le_mul ih (h c)).trans_eq (by ac_rfl)

private theorem volume_cons (n : ℕ) (b : Batch) (l : List Batch) (c : ℕ) (i : Fin 3) :
    volume c (left n (b::l)) i =
      (if b.held = i then (radix n)^min c (width (radix n) b) else 1) * volume c (left n l) i := by
  induction c with
  | zero => simp [PackedBranch.volume_eq]
  | succ c ih =>
    rw [product_succ,ih,product_succ]
    by_cases he : b.held = i
    · subst i
      by_cases h : c < width (radix n) b
      · simp only [Nat.min_eq_left (Nat.le_of_lt h),Nat.min_eq_left (Nat.succ_le_of_lt h),
          ite_true,pow_succ,left,PackedRestriction.sizes,PackedHistory.lengths,List.countP_cons,
          h,and_self,decide_true]
        exact (fun (a b c d : ℕ) => (show a*b*(c*d) = a*d*(b*c) by ac_rfl)) _ _ _ _
      · simp [Nat.min_eq_right (Nat.le_of_not_gt h),Nat.min_eq_right (by omega :
          width (radix n) b ≤ c+1),left,PackedRestriction.sizes,PackedHistory.lengths,h,Nat.mul_assoc]
    · simp [he,Ne.symm he,left,PackedRestriction.sizes,PackedHistory.lengths]

theorem volume_left (h : Wide (radix n) l c) (i : Fin 3) :
    volume c (left n l) i = (radix n)^digits n (held i l) := by
  induction l with
  | nil =>
    have e : left n [] i = (fun _ => 1) := by
      funext j
      simp [left,PackedRestriction.sizes,PackedHistory.lengths]
    simp [PackedBranch.volume_eq,held,digits,e]
  | cons b l ih =>
    rw [volume_cons,ih (fun x hx => h x (List.mem_cons_of_mem _ hx)),
      Nat.min_eq_right (h b List.mem_cons_self)]
    by_cases he : b.held = i
    · simp [he,held,digits,pow_add]
    · simp [he,held,digits]

theorem length_ratio (n : ℕ) (l : List Batch) (i : Fin 3) (j : ℕ) :
    left n l i j ≤ 2^(20*ell n) * right n l i j ∧
    right n l i j ≤ 2^(20*ell n) * left n l i j := by
  by_cases e : PackedHistory.lengths (radix n) l i j = 0
  · obtain ⟨a,b,_⟩ := empty_length e
    rw [a,b,mul_one]
    exact ⟨Nat.two_pow_pos _,Nat.two_pow_pos _⟩
  have eq := ratio e
  have h := larger n l i j
  have pos := Nat.two_pow_pos (20*ell n)
  split at eq
  next hi =>
    rw [ite_eq_left hi] at h
    exact ⟨by rw [eq,mul_comm],h.trans (Nat.le_mul_of_pos_left _ pos)⟩
  next hi =>
    rw [ite_eq_right hi] at h
    exact ⟨h.trans (Nat.le_mul_of_pos_left _ pos),by rw [eq,mul_comm]⟩

def dot (n : ℕ) (l : List Batch) (i : Fin 3) := volume (columns (radix n) l) (right n l) i

theorem dot_pos (n : ℕ) (l : List Batch) (i : Fin 3) : 0 < dot n l i :=
  volume_pos (fun j => (positive n l i j).2) _

theorem ranks_pos (l : List Batch) : 0 < ranks l := by
  induction l with
  | nil => exact Nat.one_pos
  | cons b l ih => exact Nat.mul_pos (PackedHistory.bin_pos b.fit) ih

def columnBits (n : ℕ) (l : List Batch) :=
  20*ell n*columns (radix n) l + (8+40*ell n)*l.length

theorem compare_dot (h : admissible n l) (i : Fin 3) :
    let C := columns (radix n) l
    ranks (held i l) ≤ 2^(20*ell n*C) * dot n l i ∧
    dot n l i ≤ 2^(columnBits n l) * ranks (held i l) := by
  intro C
  have width : Wide (radix n) l C := columns_spec.mpr le_rfl
  have low := volume_le (fun j => (length_ratio n l i j).1) C
  have hi := volume_le (fun j => (length_ratio n l i j).2) C
  rw [volume_left width] at low hi
  constructor
  · rw [pow_mul]
    exact (rank_bits n _).trans low
  · have count : (held i l).length ≤ l.length := List.length_filter_le _ _
    have cap := capacity_all (n:=n) (l:=held i l)
      (fun b h' => h b (List.mem_filter.mp h').1)
    rw [columnBits,pow_add,pow_mul 2 (20*ell n),mul_assoc]
    exact hi.trans (Nat.mul_le_mul_left _
      (cap.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_left _ count)))))

private theorem log_bits {x y k : ℕ} (hx : 0 < x) (hy : 0 < y) (h : x ≤ 2^k * y) :
    log (x:ℝ) ≤ k * log 2 + log (y:ℝ) := by
  have le := log_le_log (by positivity : (0:ℝ) < x)
    (by exact_mod_cast h : (x:ℝ) ≤ ((2^k:ℕ):ℝ) * y)
  rwa [log_mul (by positivity) (by positivity),binary] at le

theorem dot_log (h : admissible n l) (i : Fin 3) :
    |log (dot n l i:ℝ) - log (ranks (held i l):ℝ)| ≤ (columnBits n l:ℝ) := by
  have dp := dot_pos n l i
  have rp := ranks_pos (held i l)
  have le := (compare_dot h i).1
  have larger := Nat.le_trans le (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right _ ((8+40*ell n)*l.length))))
  have log₂ : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have bound := mul_le_mul_of_nonneg_left log₂ (Nat.cast_nonneg (α:=ℝ) (columnBits n l))
  have a := log_bits rp dp (show ranks (held i l) ≤ 2^(columnBits n l) * dot n l i from larger)
  have b := log_bits dp rp (compare_dot h i).2
  rw [abs_le]
  constructor <;> linarith

namespace Pool
open PackedPool
variable {x : History} {xs : List History}

def credit (x : History) := log (output x:ℝ) - log (input x:ℝ)

theorem crop_log (hn : 3 ≤ H) (h : Valid x) (room : H*input x < V) :
    0 < result H V x ∧
    |log (result H V x:ℝ) - log (V:ℝ) - credit x| ≤ 2 := by
  obtain ⟨f,g⟩ := PackedPool.positive h
  have v : 0 < V := by omega
  have low : V*output x ≤ 4*(input x*result H V x) :=
    two_bits hn f g room
  have high : input x*result H V x ≤ V*output x :=
    (Nat.mul_le_mul_left _ (crop_fits (by omega) f g room)).trans (entry_loss f g room).1
  have pos : 0 < result H V x := by
    by_contra! bad
    have p := Nat.mul_pos v g
    rw [show result H V x = 0 by omega,mul_zero,mul_zero] at low
    omega
  have a := log_bits (k:=2) (Nat.mul_pos v g) (Nat.mul_pos f pos) low
  have b := log_le_log (by positivity : (0:ℝ) < (input x:ℝ)*(result H V x:ℝ))
    (by exact_mod_cast high : (input x:ℝ)*(result H V x:ℝ) ≤ (V:ℝ)*output x)
  rw [Nat.cast_mul,Nat.cast_mul,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)] at a
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at b
  refine ⟨pos,?_⟩
  norm_num at a
  rw [abs_le,credit]
  constructor <;> linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem run_log (hv : 0 < V) (hn : 3 ≤ H) (hb : H < 2^B)
    (h : ∀ x ∈ xs, Valid x) (fit : Fits H B V xs) :
    0 < PackedPool.run H V xs ∧
    |log (PackedPool.run H V xs:ℝ) - log (V:ℝ) - (xs.map credit).sum| ≤ 2*(xs.length:ℝ) := by
  induction xs generalizing V with
  | nil => simp [PackedPool.run,hv]
  | cons x xs ih =>
    have ok := h x List.mem_cons_self
    have room := (Nat.mul_lt_mul_of_pos_right hb (PackedPool.positive ok).1).trans_le fit.1
    obtain ⟨pos,one⟩ := crop_log hn ok room
    obtain ⟨out,tail⟩ := ih pos (fun y hy => h y (List.mem_cons_of_mem _ hy)) fit.2.2
    refine ⟨out,?_⟩
    rw [PackedPool.run,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,abs_le]
    constructor <;> linarith [abs_le.mp one,abs_le.mp tail]

end Pool

def expense (n : ℕ) (bands : List ℕ) (l : List Batch) :=
  20*ell n*columns (radix n) l + 55*ell n*l.length + 2*bands.length + 3

def fee (T : Trace s n μ) (bands : List ℕ) := expense n bands (T.group bands)

private theorem add_fees (T : Trace s n μ) (gs : List (List ℕ)) :
    (gs.map (fee T)).sum ≤ 20*(integers n (gs.map T.group)*ell n) +
      55*(moves (gs.map T.group)*ell n) + 2*gs.flatten.length + 3*gs.length := by
  induction gs with
  | nil => simp [integers,moves]
  | cons g gs ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.flatten_cons,List.length_append,
      List.length_cons,show integers n (T.group g::gs.map T.group) =
        3*columns (radix n) (T.group g) + integers n (gs.map T.group) by rfl,
      show moves (T.group g::gs.map T.group) = (T.group g).length + moves (gs.map T.group) by
        simp [moves],Nat.add_mul,Nat.add_mul,fee,expense,
      Nat.mul_right_comm 20,Nat.mul_right_comm 55,
      Nat.mul_assoc 20 (columns _ _),Nat.mul_assoc 55 (T.group g).length,
      Nat.mul_assoc 3 (columns _ _)]
    omega

theorem total_fees [Fact (μ^2 ≤ n)] (T : Trace s n μ) (hn : 257 ≤ n) (hd : n*r n*ell n ≤ d)
    (hu : d ≤ n^5) (hs : s ≤ 2*d) :
    ((mesh n).reverse.map (fee T)).sum ≤ 800*d := by
  obtain ⟨c,m,_,h⟩ := T.aggregate hn Fact.out (by omega)
  have ep := ell_pos n
  have rp := (Population.mesh_size hn).1
  have hℓ : ell n ≤ d := (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) rp)).trans hd
  have nd : n ≤ d := (Nat.le_mul_of_pos_right _ rp).trans ((Nat.le_mul_of_pos_right _ ep).trans hd)
  have num : (mesh n).reverse.length ≤ n+2 := by simpa [Trace.lists] using h
  have len : (mesh n).reverse.flatten.length = n := by
    rw [List.length_flatten,List.map_reverse,List.sum_reverse,← List.length_flatten,
      mesh,BlockVariance.groups_flat (Nat.mul_pos rp ep),List.length_range]
  have step := Nat.mul_le_mul_right (ell n) m
  rw [Nat.mul_left_comm n 6,Nat.mul_assoc 6] at step
  apply (add_fees T (mesh n).reverse).trans
  change 20*(integers n T.lists*ell n)+55*(moves T.lists*ell n)+_+_ ≤ _
  rw [len]
  omega

open ThinMatmul.Dyadic (level)

def blocks (T : Trace s n μ) (i : Fin 3) (bands : List ℕ) :=
  PackedPool.contraction (ZeroTilt.moves T i) (level n) (ell n) bands

def settled (T : Trace s n μ) (i : Fin 3) (bands : List ℕ) :=
  PackedPool.run (n^50) (size 29 n s) (blocks T i bands)

theorem loan_bits (s n : ℕ) : size 29 n s = 2^(29*s*2^(level n)*(ell n)^3) := by
  unfold size loan r
  congr 1
  ac_rfl

theorem valid_blocks [Fact (μ^2 ≤ n)] (T : Trace s n μ) (i : Fin 3) (hn : 257 ≤ n) (bands : List ℕ) :
    ∀ x ∈ blocks T i bands, PackedPool.Valid x := by
  intro x hx
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hx
  exact (PackedPool.block_stats ((ZeroTilt.prescribed T i).trace (by omega) Fact.out) _ _).1

theorem block_count (T : Trace s n μ) (i : Fin 3) (bands : List ℕ) :
    (blocks T i bands).length ≤ bands.length + 1 := by
  rw [blocks,PackedPool.contraction,List.length_map,List.length_reverse]
  have hp := Nat.pow_pos (n:=2) (ell_pos n)
  apply Nat.le_of_mul_le_mul_right _ hp
  rw [Nat.succ_mul]
  exact (BlockVariance.parts_count hp bands).trans
    (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hp) _)

theorem settle_log [Fact (μ^2 ≤ n)] (T : Trace s n μ) (i : Fin 3) (hn : 257 ≤ n)
    (roots : 0 < s) {bands : List ℕ} (mem : bands ∈ mesh n) :
    0 < settled T i bands ∧
    |log (settled T i bands:ℝ) - log (size 29 n s:ℝ) -
      ((blocks T i bands).map Pool.credit).sum| ≤ 2*((bands.length:ℝ)+1) := by
  have e := room_ell hn
  have fit := (PackedPool.pooled_group (by omega : 4 ≤ n) Fact.out
    (ZeroTilt.prescribed T i) roots (Population.level_ell n).1 e (Population.ell_lower n) mem).1
  rw [← loan_bits] at fit
  have gap : n^50 < 2^(s*2^(level n)*(ell n)^3) := by
    apply Nat.lt_of_le_of_lt (Nat.pow_le_pow_left (Population.ell_lower n) _)
    rw [← pow_mul,mul_comm (ell n) 50]
    apply Nat.pow_lt_pow_right (by decide : 1 < 2)
    apply Nat.lt_of_lt_of_le _ (Nat.le_mul_of_pos_left _ (Nat.mul_pos roots (Nat.two_pow_pos _)))
    have := Nat.pow_le_pow_left e 2
    rw [Nat.pow_succ]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (ell_pos n)
  have large : 3 ≤ n^50 := Nat.le_trans (by omega) (Nat.le_self_pow (by decide) n)
  obtain ⟨ok,h⟩ := Pool.run_log (by unfold size; positivity) large gap (valid_blocks T i hn _) fit
  have cnt : ((blocks T i bands).length:ℝ) ≤ bands.length+1 := by exact_mod_cast block_count T i bands
  exact ⟨ok,h.trans (mul_le_mul_of_nonneg_left cnt (by norm_num))⟩

def receipt (T : Trace s n μ) (i : Fin 3) (bands : List ℕ) : Receipt where
  returned := max 1 (settled T i bands * dot n (T.group bands) i)
  positive := Nat.lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  score := ZeroTilt.paid T i bands
  nonneg := ZeroTilt.paid_nonneg T i bands

theorem receipt_return [Fact (μ^2 ≤ n)] (T : Trace s n μ) (i : Fin 3) (hn : 257 ≤ n)
    (roots : 0 < s) {bands : List ℕ} (mem : bands ∈ mesh n) :
    (receipt T i bands).returned = settled T i bands * dot n (T.group bands) i :=
  max_eq_right (Nat.mul_pos (settle_log T i hn roots mem).1 (dot_pos ..))

private theorem expense_eq (n : ℕ) (bands : List ℕ) (l : List Batch) :
    (columnBits n l:ℝ) + 7*ell n*l.length + 2*((bands.length:ℝ)+1)+1 ≤
      (expense n bands l:ℝ) := by
  have h : 1 ≤ (ell n:ℝ) := by exact_mod_cast ell_pos n
  unfold columnBits expense
  push_cast
  linarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) l.length)]

theorem group_cost [Fact (μ^2 ≤ n)] (T : Trace s n μ) (i : Fin 3) (hn : 257 ≤ n)
    (roots : 0 < s) (hs : s ≤ 2*n^5) {bands : List ℕ} (mem : bands ∈ mesh n)
    (balance : let earned := ((blocks T i bands).map Pool.credit).sum
      let debt := ZeroTilt.paid T i bands -
        (earned + log (ranks (held i (T.group bands)):ℝ))
      0 ≤ debt ∧ debt ≤ 7*ell n*log 2*(T.group bands).length) :
    receiptCost (size 29 n s) (receipt T i bands) ≤ (fee T bands:ℝ) := by
  have small : admissible n (T.group bands) := by
    intro b hb
    obtain ⟨_,_,h⟩ := List.mem_flatMap.mp hb
    exact (T.interval_width (by omega) Fact.out hs h).1.trans (hs.trans (radix_size n).2)
  obtain ⟨pos,h⟩ := settle_log T i hn roots mem
  have dp := dot_pos n (T.group bands) i
  have cap := dot_log small i
  have le : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have de := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le
    (show 0 ≤ 7*(ell n:ℝ) by positivity)) (Nat.cast_nonneg (α:=ℝ) (T.group bands).length)
  unfold fee
  apply le_trans _ (expense_eq n bands (T.group bands))
  rw [receiptCost,receipt_return T i hn roots mem,Nat.cast_mul,log_mul (by positivity) (by positivity),
    show (receipt T i bands).score = ZeroTilt.paid T i bands by rfl]
  dsimp only at balance
  apply add_le_add _ le
  rw [abs_le]
  constructor <;> linarith only [balance.1,balance.2,de,abs_le.mp h,abs_le.mp cap]

def receipts (T : Trace s n μ) (i : Fin 3) := (mesh n).reverse.map (receipt T i)

theorem receipt_scores (T : Trace s n μ) (i : Fin 3) :
    score (receipts T i) = ((mesh n).reverse.map (ZeroTilt.paid T i)).sum := by
  rw [score,receipts,List.map_map]; rfl

private theorem bills_from [Fact (μ^2 ≤ n)] (T : Trace s n μ) (i : Fin 3) (hn : 257 ≤ n)
    (hd : n*r n*ell n ≤ d) (hu : d ≤ n^5) (hs : s ≤ 2*d)
    (cost : ∀ bands ∈ mesh n, receiptCost (size 29 n s) (receipt T i bands) ≤ (fee T bands:ℝ)) :
    bill (size 29 n s) (receipts T i) ≤ 800*(d:ℝ) := by
  rw [bill,receipts,List.map_map]
  have upper : ((((mesh n).reverse.map (fee T)).sum:ℕ):ℝ) ≤ 800*d := by
    exact_mod_cast total_fees T hn hd hu hs
  apply le_trans _ upper
  generalize eq : (mesh n).reverse = ls
  have mem : ∀ b ∈ ls, b ∈ mesh n := fun b h => List.mem_reverse.mp (eq.symm ▸ h)
  clear eq
  induction ls with
  | nil => simp
  | cons b l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Nat.cast_add]
    exact add_le_add (cost _ (mem _ List.mem_cons_self))
      (ih fun c hc => mem _ (List.mem_cons_of_mem _ hc))

theorem bills (T : Trace s n 0) (i : Fin 3) (hn : 257 ≤ n)
    (hd : n*r n*ell n ≤ d) (hu : d ≤ n^5) (roots : 0 < s) (hs : s ≤ 2*d) :
    bill (size 29 n s) (receipts T i) ≤ 800*(d:ℝ) := by
  refine bills_from T i hn hd hu hs ?_
  intro bands mem
  apply group_cost T i hn roots (by omega) mem
  have eq : ((blocks T i bands).map Pool.credit).sum +
      log (ranks (held i (T.group bands)):ℝ) =
      ZeroTilt.paid T i bands - ZeroTilt.debt T i bands :=
    ZeroTilt.pooled_group T i bands (ZeroTilt.moves T i)
      (fun q h j => (ZeroTilt.prescribed T i q h j).2.2)
  dsimp only
  rw [eq,sub_sub_cancel]
  exact ZeroTilt.debt_bound T i bands (by omega) (by omega)

def plans (a : Three n d μ) (i : Fin 3) : Plan :=
  ⟨receipts a.a i, receipts a.b i, receipts a.c i⟩

end
end ThinMatmul.RunLoans
