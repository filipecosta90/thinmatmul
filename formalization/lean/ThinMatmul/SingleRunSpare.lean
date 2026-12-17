import ThinMatmul.SingleRunBudget

/-!
# Reserving the shear digits outside the group floors

If H copies are held out as an independent index, group division
is performed on the active count only. Its remainder can cost at
most one group price per active copy. A small additive allowance
at the beginning suffices to recover the prescribed final count.
-/
namespace ThinMatmul.SingleRun
open Population (ell r ell_pos mesh_size)
open PackedHistory (Batch)
variable {n d M I J H B K : Nat} {l : List Batch} {gs : Lists}

def sumPrices (n : Nat) (gs : Lists) := (gs.map (price n)).sum

private theorem issued_extra (h : I ≤ H*(J+B)) (l : List Batch) :
    issued n I l ≤ H*(issued n J l + B + price n l) := by
  let p := price n l
  let R := ranks l
  have pos : 0 < p := price_positive n l
  have small : R ≤ p := ranks_le_price n l
  have fit : J+B ≤ p*(J/p)+(B+p) := by
    have := Nat.div_add_mod J p
    have := Nat.mod_lt J pos
    omega
  have a : p*(I/p) ≤ H*(p*(J/p)+(B+p)) :=
    Nat.le_trans (Nat.mul_div_le _ _) (Nat.le_trans h (Nat.mul_le_mul_left _ fit))
  change R*(I/p) ≤ H*(R*(J/p)+B+p)
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _ = R*(p*(I/p)) := by ac_rfl
    _ ≤ R*(H*(p*(J/p)+(B+p))) := Nat.mul_le_mul_left R a
    _ = H*(p*(R*(J/p))+R*(B+p)) := by rw [Nat.mul_left_comm R H,Nat.mul_add]; ac_rfl
    _ ≤ H*(p*(R*(J/p))+p*(B+p)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ small) _)
    _ = _ := by rw [← Nat.mul_add, Nat.add_assoc, Nat.mul_left_comm H p]

/-- Compare two genuine runs, including all intermediate floors. -/
theorem run_extra (h : I ≤ H*(J+B)) (gs : Lists) :
    run n I gs ≤ H*(run n J gs + B + sumPrices n gs) := by
  induction gs generalizing I J B with
  | nil => simpa [run,sumPrices] using h
  | cons l gs ih =>
    have step := ih (J:=issued n J l) (B:=B + price n l) (by
      rw [← Nat.add_assoc]; exact issued_extra (n:=n) h l)
    rw [run,run,show sumPrices n (l::gs) = price n l + sumPrices n gs by rfl]
    simpa only [Nat.add_assoc] using step

theorem run_superadd (h : I+J ≤ B) (gs : Lists) :
    run n I gs + run n J gs ≤ run n B gs := by
  induction gs generalizing I J B with
  | nil => exact h
  | cons l gs ih =>
    rw [run,run,run]
    apply ih
    rw [issued,issued,issued,← Nat.mul_add]
    apply Nat.mul_le_mul_left
    apply (Nat.le_div_iff_mul_le (price_positive _ _)).mpr
    rw [Nat.mul_comm, Nat.mul_add]
    exact Nat.le_trans (Nat.add_le_add (Nat.mul_div_le _ _) (Nat.mul_div_le _ _)) h

/-- Reserve H copies for parallel use, run on the smaller active
population, and restore H at exit. The allowance E must generate
enough active copies to pay the sum of prices. -/
theorem restore {E : Nat} (h : sumPrices n gs ≤ run n E gs) (H J : Nat) :
    run n (H*J) gs ≤ H*run n (J+E) gs ∧
    H*run n (J+E) gs ≤ run n (H*J) gs + H*(E+sumPrices n gs) := by
  constructor
  · have step := run_extra (n:=n) (H:=H) (I:=H*J) (J:=J) (B:=0) (by simp) gs
    rw [Nat.add_zero] at step
    exact Nat.le_trans step (Nat.mul_le_mul_left _
      (Nat.le_trans (Nat.add_le_add_left h _) (run_superadd (Nat.le_refl _) gs)))
  · have mult (k : Nat) : k*run n (J+E) gs ≤ run n (k*(J+E)) gs := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.succ_mul,Nat.succ_mul]
        exact Nat.le_trans (Nat.add_le_add_right ih _) (run_superadd (Nat.le_refl _) gs)
    have upper := run_extra (n:=n) (H:=1) (I:=H*(J+E)) (J:=H*J) (B:=H*E)
      (by simp [Nat.mul_add]) gs
    rw [Nat.one_mul] at upper
    by_cases pos : 0 < H
    · rw [Nat.mul_add H E]
      rw [Nat.add_assoc] at upper
      exact Nat.le_trans (mult H) (Nat.le_trans upper
        (Nat.add_le_add_left (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ pos) _) _))
    · simp [Nat.eq_zero_of_not_pos pos]

theorem run_prefix (n I : Nat) (u v : Lists) : run n I (u++v) ≤ run n I u := by
  induction u generalizing I with
  | nil => exact nonincrease n I v
  | cons l u ih => exact ih (issued n I l)

theorem restore_prefix {E : Nat} (h : sumPrices n gs ≤ run n E gs) (H J : Nat)
    (u v : Lists) (eq : u ++ v = gs) :
    run n (H*J) u ≤ H*run n (J+E) u ∧
    H*run n (J+E) u ≤ run n (H*J) u + H*(E+sumPrices n gs) := by
  have fewer : sumPrices n u ≤ sumPrices n gs := by
    rw [← eq,sumPrices,sumPrices,List.map_append,List.sum_append]
    exact Nat.le_add_right _ _
  have left := restore (Nat.le_trans fewer (Nat.le_trans h
    (eq ▸ run_prefix n E u v : run n E gs ≤ run n E u))) H J
  exact ⟨left.1,Nat.le_trans left.2 (Nat.add_le_add_left (Nat.mul_le_mul_left _
    (Nat.add_le_add_left fewer _)) _)⟩

namespace Spare
def volume (n d : Nat) := d*(r n*ell n)*ell n
def reserved (n d : Nat) := (2^(12*ell n))^(d*(r n*ell n))
def initial (K n d : Nat) := 2^(2*K*d*(r n*ell n)*ell n)
def active (K n d : Nat) := 2^((2*K-12)*volume n d)
def allowance (n d : Nat) := 2^(20532*d+480*volume n d)
def start (K n d : Nat) := active K n d + allowance n d

theorem reserved_eq (n d : Nat) : reserved n d = 2^(12*volume n d) := by
  rw [reserved,← Nat.pow_mul,volume]
  congr 1
  ac_rfl

theorem split (hk : 10504 ≤ K) (n d : Nat) :
    initial K n d = reserved n d * active K n d := by
  rw [reserved_eq,active,← Nat.pow_add,← Nat.add_mul,Nat.add_sub_of_le (by omega)]
  unfold initial volume
  congr 1
  ac_rfl

private theorem charge (a : Three n d M) (hn : 257 ≤ n) (hm : M^2 ≤ n)
    (hd : n*r n*ell n ≤ d) (hu : d ≤ n^5) :
    sumPrices n a.lists ≤ 2^(10268*d+480*volume n d) := by
  let bound := 2^(10264*d+480*volume n d)
  have each : ∀ l ∈ a.lists, price n l ≤ bound := by
    intro l h
    obtain ⟨small,cap⟩ := a.each hn hm hd hu h
    refine Nat.le_trans (price_bits small) (Nat.pow_le_pow_right (by decide)
      (Nat.add_le_add (Nat.le_trans (charge_member h) (total_loss a hn hm hd hu)) ?_))
    apply Nat.le_trans (Nat.mul_le_mul_left _ cap)
    rw [volume,show 480=40*12 by decide]
    exact Nat.le_of_eq (by ac_rfl)
  have s : sumPrices n a.lists ≤ a.lists.length * bound := by
    simpa only [sumPrices,Nat.mul_one] using
      SingleRun.charge (l:=a.lists) (p:=1) (f:=price n) (q:=bound)
        (fun i hi => by rw [Nat.mul_one]; exact each i hi)
  have four := (three_counts a hn hm hd hu).2.2.2
  have len : a.lists.length ≤ 2^(4*d) := Nat.le_trans four
    (Nat.le_of_lt Nat.lt_two_pow_self)
  apply Nat.le_trans s
  apply Nat.le_trans (Nat.mul_le_mul_right _ len)
  unfold bound
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem price_le_sum (h : l ∈ gs) : price n l ≤ sumPrices n gs := by
  induction gs with
  | nil => contradiction
  | cons g gs ih =>
    rw [show sumPrices n (g::gs) = price n g + sumPrices n gs by rfl]
    rcases List.mem_cons.mp h with rfl|h
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

theorem allowance_covers (a : Three n d M) (hn : 257 ≤ n) (hm : M^2 ≤ n)
    (hd : n*r n*ell n ≤ d) (hu : d ≤ n^5) :
    ready n (allowance n d) a.lists ∧ sumPrices n a.lists ≤ run n (allowance n d) a.lists := by
  have bound := charge a hn hm hd hu
  have budget : ∀ l ∈ a.lists, price n l ≤ 2^(10268*d+480*volume n d) := by
    intro l hl
    exact Nat.le_trans (price_le_sum hl) bound
  have loss_le := total_loss a hn hm hd hu
  have start : 2^(loss n a.lists + (10268*d+480*volume n d)) ≤ allowance n d :=
    Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨ok,pay⟩ := paid (fun _ h => (a.each hn hm hd hu h).1) budget start
  refine ⟨ok,Nat.le_trans bound ?_⟩
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (loss n a.lists))
  rw [← Nat.pow_add]
  exact Nat.le_trans start pay

private theorem available (a : Three n d M) (hn : 257 ≤ n) (hm : M^2 ≤ n)
    (hd : n*r n*ell n ≤ d) (hu : d ≤ n^5) (hk : 10504 ≤ K) :
    2^(volume n d) * (reserved n d * (allowance n d + sumPrices n a.lists)) ≤
      run n (initial K n d) a.lists := by
  have bound := (allowance_covers a hn hm hd hu).2
  have small := Nat.le_trans bound (nonincrease n (allowance n d) a.lists)
  have pos := Nat.le_trans (Nat.le_mul_of_pos_right n
    (Nat.mul_pos (mesh_size hn).1 (ell_pos n))) (by rw [← Nat.mul_assoc]; exact hd : n*(r n*ell n) ≤ d)
  have dbl : 2*d ≤ volume n d := by
    rw [Nat.mul_comm 2]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (show 2 ≤ ell n from Nat.le_trans
      (by decide) (room_ell hn))) (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _
        (Nat.mul_pos (mesh_size hn).1 (ell_pos n))))
  have full : 2^(21008*d*(r n*ell n)*ell n) ≤ initial K n d :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (by omega))))
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (10264*d))
  apply Nat.le_trans _ (initial_copies a hn hm hd hu full).2
  apply Nat.le_trans _ full
  have plus : allowance n d + sumPrices n a.lists ≤ 2*allowance n d := by omega
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ plus)))
  rw [reserved_eq,allowance,← Nat.pow_succ',← Nat.pow_add,← Nat.pow_add,← Nat.pow_add,
    show 21008*d*(r n*ell n)*ell n = 21008*volume n d by unfold volume; ac_rfl]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem ready_mono (h : ready n I gs) (le : I ≤ J) : ready n J gs := by
  induction gs generalizing I J with
  | nil => trivial
  | cons l gs ih =>
    exact ⟨Nat.le_trans h.1 le,ih h.2 (Nat.mul_le_mul_left _ (Nat.div_le_div_right le))⟩

/-- The active population excludes the dσ digits of size 2^(12ℓ).
After restoring those digits, every prefix supplies at least the
original number of copies. The relative excess, even at entry,
is at most 2^(-dσℓ). -/
theorem every_prefix (a : Three n d M) (hn : 257 ≤ n) (hm : M^2 ≤ n)
    (hd : n*r n*ell n ≤ d) (hu : d ≤ n^5) (hk : 10504 ≤ K) :
    ready n (start K n d) a.lists ∧
    ∀ u v, u ++ v = a.lists →
      let ideal := run n (initial K n d) u
      let actual := reserved n d * run n (start K n d) u
      ideal ≤ actual ∧ 2^(volume n d) * actual ≤ (2^(volume n d)+1) * ideal := by
  obtain ⟨ok,h⟩ := allowance_covers a hn hm hd hu
  refine ⟨ready_mono ok (Nat.le_add_left _ _),?_⟩
  intro u v eq
  have extra := Nat.le_trans (available a hn hm hd hu hk)
    (eq ▸ run_prefix n (initial K n d) u v :
      run n (initial K n d) a.lists ≤ run n (initial K n d) u)
  rw [split hk n d] at extra ⊢
  obtain ⟨lo,hi⟩ := restore_prefix h (reserved n d) (active K n d) u v eq
  refine ⟨lo,?_⟩
  apply Nat.le_trans (Nat.mul_le_mul_left _ hi)
  rw [Nat.mul_add,Nat.add_mul,Nat.one_mul]
  exact Nat.add_le_add_left extra _

theorem three_runs (a : Three n d M) (hn : 257 ≤ n) (hm : M^2 ≤ n)
    (hd : n*r n*ell n ≤ d) (hu : d ≤ n^5) (hk : 10504 ≤ K) :
    let H := (2^(12*ell n))^(d*(r n*ell n))
    let A := 2^(2*K*d*(r n*ell n)*ell n)
    let I := run n A a.lists
    let J := H * run n (start K n d) a.lists
    let D := 2^(d*(r n*ell n)*ell n)
    ready n (start K n d) a.lists ∧ A ≤ H * start K n d ∧
    D * (H * start K n d) ≤ (D+1) * A ∧ I ≤ J ∧ D * J ≤ (D+1) * I := by
  obtain ⟨ok,prefixes⟩ := every_prefix a hn hm hd hu hk
  exact ⟨ok,(prefixes [] a.lists rfl).1,(prefixes [] a.lists rfl).2,
    prefixes a.lists [] (List.append_nil _)⟩

end Spare
end ThinMatmul.SingleRun
