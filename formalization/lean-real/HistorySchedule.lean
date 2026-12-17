import WindowAllocate
import ClockSeek

/-!
The schedule passed from one block to the next contains only finite ranks,
not the selected subsets themselves. This module computes it using the
multiplicative recurrence, without Pascal recursion, and meters the held
rank tests. Registers for ranks count their bit width even on failed tests.
Lists are persistent: prepending one pair takes a constant number of cells.
-/
set_option maxHeartbeats 600000
namespace ThinMatmul.ChainRows.Prefix.HistoryCost
open IntegralAlgebra
open IntegralAlgebra.VectorBranch (Fixed Selected)
open Recover (selectedList fixedDec)
open PackedHistory (History Batch Rank bin bin_le all all_length)
open SingleRun (ranks)
open LiveCap.Computed.Unrank

variable {A : Type} {l : List Batch}
def mass (l : List Batch) := (l.map Batch.s).sum
def height (l : List Batch) := mass l + l.length + 1

theorem ranks_pos (l : List Batch) : 0 < ranks l := by
  induction l with
  | nil => exact Nat.zero_lt_one
  | cons b l ih => exact Nat.mul_pos (PackedHistory.bin_pos b.fit) ih

theorem smaller (b : Batch) (l : List Batch) :
    ranks l ≤ ranks (b::l) ∧ b.M ≤ ranks (b::l) := by
  exact ⟨Nat.le_mul_of_pos_left _ (PackedHistory.bin_pos b.fit),
    Nat.le_mul_of_pos_right _ (ranks_pos l)⟩

theorem bound (l : List Batch) : ranks l ≤ 2^mass l := by
  induction l with
  | nil => exact Nat.le_refl 1
  | cons b l ih =>
    rw [show mass (b::l) = b.s + mass l from rfl,pow_add]
    exact Nat.mul_le_mul (bin_le ..) ih

def ordinals (b : Batch) : List (Rank b) :=
  cast (congrArg (fun n => List (Fin n)) (rise_eq b.s b.k))
    (List.finRange (rise b.s b.k).value)

theorem ordinals_eq (b : Batch) : ordinals b = List.finRange b.M := by
  have f : ∀ a c : ℕ, ∀ e : a = c, cast (congrArg (fun n => List (Fin n)) e) (List.finRange a) = List.finRange c := by
    intro a c e; cases e; rfl
  exact f _ _ (rise_eq b.s b.k)

def rows : (l : List Batch) → Run (List (History l))
  | [] => ⟨[()],2,1⟩
  | b::l =>
    let s := rows l
    let c := rise b.s b.k
    let u := ordinals b
    ⟨PackedDigit.cross u s.value,
      s.ops + 2*c.ops + 6*(u.length+1) + 8*u.length*s.value.length,
      max s.peak (max c.peak c.value)⟩

theorem rows_eq (l : List Batch) : (rows l).value = all l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [rows,ordinals_eq,ih,all]

theorem rows_cost (l : List Batch) :
    (rows l).ops ≤ 32 * height l * ranks l ∧ (rows l).peak ≤ 2^(2 * height l) := by
  induction l with
  | nil => exact ⟨by decide,by decide⟩
  | cons b l ih =>
    have e : height (b::l) = height l + b.s + 1 := by
      simp only [height,mass,List.map_cons,List.sum_cons,List.length_cons]; omega
    obtain ⟨u,v⟩ := rise_cost b.s b.k b.fit
    obtain ⟨a,c⟩ := smaller b l
    simp only [rows,ordinals_eq,List.length_finRange,u,rows_eq,all_length,rise_eq,max_le_iff]
    refine ⟨?_, ih.2.trans (Nat.pow_le_pow_right (by decide) (by omega)),
      v.trans (Nat.pow_le_pow_right (by decide) (by omega)),
      (bin_le ..).trans (Nat.pow_le_pow_right (by decide) (by omega))⟩
    have base := ih.1.trans (Nat.mul_le_mul_left _ a)
    have g := Nat.le_mul_of_pos_right b.s (ranks_pos (b::l))
    have h := ranks_pos (b::l)
    rw [show 8*b.M*(l.map Batch.M).prod = 8 * ranks (b::l) from Nat.mul_assoc ..,e]
    have := b.fit
    nlinarith only [this,base,g,h,c]

/-- Each comparison reads the two ranks of one job and its held leg.
This implementation scans all of them even if one comparison fails. -/
def tests : {l : List Batch} → (x y : History l) → Run Bool
  | [], _, _ => ⟨true,2,1⟩
  | b::_, x, y =>
    let s := tests x.2 y.2
    ⟨s.value && decide (b.held = 0 → y.1 = x.1),
      s.ops+8, max s.peak (max 2 (max x.1.val y.1.val))⟩

theorem tests_eq (x y : History l) : (tests x y).value = true ↔ Fixed 0 x y := by
  induction l with
  | nil => exact iff_of_true rfl trivial
  | cons b l ih =>
    simp only [tests,Bool.and_eq_true,decide_eq_true_eq,ih,Fixed,and_comm]

theorem tests_cost (x y : History l) :
    (tests x y).ops = 8*l.length+2 ∧ (tests x y).peak ≤ 2^(2*height l) := by
  induction l with
  | nil => exact ⟨rfl,Nat.two_pow_pos _⟩
  | cons b l ih =>
    have e : height (b::l) = height l + b.s + 1 := by
      simp only [height,mass,List.map_cons,List.sum_cons,List.length_cons]; omega
    have h : b.M ≤ 2^(2*height (b::l)) :=
      (bin_le ..).trans (Nat.pow_le_pow_right (by decide) (by omega))
    obtain ⟨u,v⟩ := ih x.2 y.2
    simp only [tests,List.length_cons,max_le_iff,u]
    exact ⟨by omega, v.trans (Nat.pow_le_pow_right (by decide) (by omega)),
      Nat.le_self_pow (by omega) _,x.1.isLt.le.trans h,y.1.isLt.le.trans h⟩

def restrict (x : History l) : List (History l) → Run (List (Selected 0 x))
  | [] => ⟨[],1,1⟩
  | y::ys =>
    let r := restrict x ys
    let t := tests x y
    ⟨if e : t.value then ⟨y,(tests_eq x y).mp e⟩ :: r.value else r.value,
      r.ops+t.ops+6,max r.peak t.peak⟩

theorem restrict_eq (x : History l) (ys : List (History l)) :
    (restrict x ys).value = @selectedList _ (Fixed 0 x) (fixedDec _ x) ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : Fixed 0 x y
    · simp only [restrict,dite_eq_left ((tests_eq x y).mpr h),ih,
        selectedList,List.filterMap_cons,dite_eq_left h]
    · simp only [restrict,dite_eq_right (mt (tests_eq x y).mp h),ih,
        selectedList,List.filterMap_cons,dite_eq_right h]

theorem restrict_cost (x : History l) (ys : List (History l)) :
    (restrict x ys).ops = (8*l.length+8)*ys.length + 1 ∧
    (restrict x ys).peak ≤ 2^(2*height l) := by
  induction ys with
  | nil => exact ⟨rfl,Nat.two_pow_pos _⟩
  | cons y ys ih =>
    simp only [restrict,(tests_cost x y).1,ih.1,List.length_cons,max_le_iff]
    exact ⟨by ring,ih.2,(tests_cost x y).2⟩

def table (x : History l) : Run (List (Selected 0 x)) :=
  let r := rows l
  let s := restrict x r.value
  ⟨s.value,r.ops+s.ops+2,max r.peak s.peak⟩

theorem table_eq (x : History l) : (table x).value = (choices x).entries := by
  simp only [table,rows_eq,restrict_eq]; rfl

theorem choices_size (x : History l) : (choices x).size ≤ ranks l :=
  (List.length_filterMap_le ..).trans_eq (all_length l)

theorem table_cost (x : History l) :
    (table x).ops ≤ 44 * height l * ranks l ∧ (table x).peak ≤ 2^(2*height l) := by
  have a : l.length + 1 ≤ height l := by unfold height;omega
  have b := Nat.mul_le_mul_right (ranks l) a
  have p := ranks_pos l
  simp only [table,rows_eq,(restrict_cost ..).1,max_le_iff]
  refine ⟨?_, (rows_cost _).2,(restrict_cost ..).2⟩
  rw [show (all l).length = ranks l from all_length l]
  nlinarith only [b,p,(rows_cost l).1]

theorem table_price (x : History l) :
    tariff (table x) ≤ 44 * height l * ranks l * (2*height l+1)^2 := by
  refine Nat.mul_le_mul (table_cost _).1 (Nat.pow_le_pow_left (Nat.succ_le_succ ?_) _)
  by_cases h : (table x).peak = 0
  · rw [h]; exact Nat.zero_le _
  exact Nat.le_of_lt_succ ((Nat.log2_lt h).mpr
    ((table_cost x).2.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))))

end ThinMatmul.ChainRows.Prefix.HistoryCost
