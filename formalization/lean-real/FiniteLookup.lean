import FiniteCatalog

/-! A division-free row lookup. Each subtraction, comparison and counter
update charges its integer operands. The scan returns the selected record
by reference. No fields of the record are copied or evaluated during lookup. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
namespace ThinMatmul.BudgetTransfer.Flat
open ShortListScale ScanCost
variable {n : ℕ}

namespace Lookup

/-- Repeated subtraction computes a ceiling. The second output records
the integers inspected in each round, including the recursion counter. -/
def divide (v : ℕ) : ℕ → ℕ → ℕ × List ℕ
  | 0,x => (0,[x])
  | r+1,x =>
    if x = 0 then (0,[0]) else
    let z := divide v r (x-v)
    (z.1+1,(r+1)::x::v::(x-v)::(z.1+1)::z.2)

theorem succ {x v : ℕ} (h : 0 < x) (p : 0 < v) :
    cutoff x v = cutoff (x-v) v + 1 := by
  have m : 0 < cutoff x v := by
    by_contra! e
    have := (cutoff_le_iff p).mp e
    simp at this
    omega
  apply le_antisymm
  · rw [cutoff_le_iff p,Nat.add_mul,one_mul]
    have := (cutoff_le_iff p).mp (le_refl (cutoff (x-v) v))
    omega
  · have : cutoff (x-v) v ≤ cutoff x v - 1 := by
      rw [cutoff_le_iff p,Nat.sub_mul,one_mul]
      exact Nat.sub_le_sub_right ((cutoff_le_iff p).mp (le_refl _)) v
    omega

theorem divide_spec {v r x : ℕ} (hv : 0 < v) (hx : x ≤ r) :
    let z := divide v r x
    z.1 = cutoff x v ∧ z.1 ≤ x ∧ z.2.length ≤ 5*x+1 ∧
    ∀ j ∈ z.2, j ≤ max v r := by
  induction r generalizing x with
  | zero =>
    have e : x = 0 := by omega
    have u : cutoff 0 v = 0 := Nat.eq_zero_of_le_zero ((cutoff_le_iff hv).mpr (by simp))
    simp [e,divide,u]
  | succ r ih =>
    by_cases z : x = 0
    · have u : cutoff 0 v = 0 := Nat.eq_zero_of_le_zero ((cutoff_le_iff hv).mpr (by simp))
      simp [divide,z,u]
    have hp : 0 < x := by omega
    obtain ⟨eq,bill,cost,cap⟩ := ih (x:=x-v) (by omega)
    simp only [divide,ite_eq_right z,eq,succ hp hv,List.length_cons]
    refine ⟨True.intro,by omega,by omega,?_⟩
    intro i hi
    simp only [List.mem_cons] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | hi <;> [omega;omega;omega;omega;omega;skip]
    exact (cap _ hi).trans (by omega)

/-- Search the depth and entry lists together. -/
def probe (d : ℕ) : List (DepthIndex n) → List (Entry n) → Option (Entry n) × List ℕ
  | i::is,b::bs =>
    if d = i.val.val then (some b,[d,i.val.val]) else
    let z := probe d is bs
    (z.1,d :: i.val.val :: z.2)
  | _,_ => (none,[])

theorem probe_bill (d : ℕ) (is : List (DepthIndex n)) (bs : List (Entry n)) :
    (probe d is bs).2.length ≤ 2*is.length ∧
    ∀ i ∈ (probe d is bs).2, i ≤ max d (n^5) := by
  induction is generalizing bs with
  | nil => simp [probe]
  | cons x xs ih =>
    cases bs with
    | nil => simp [probe]
    | cons b bs =>
      obtain ⟨len,bnd⟩ := ih bs
      have := x.val.isLt
      simp only [probe,List.length_cons]
      split <;> constructor
      · simp
      · intro i hi; simp at hi; omega
      · simp; omega
      · intro i hi
        simp only [List.mem_cons] at hi
        rcases hi with rfl | rfl | hi
        · omega
        · omega
        exact bnd i hi

def rank {A : Type} [DecidableEq A] (xs : List A) (x : A) := xs.idxOf x

theorem probe_eq (d : DepthIndex n) (is : List (DepthIndex n)) (bs : List (Entry n)) :
    (probe d.val.val is bs).1 = bs[rank is d]? ∨ d ∉ is := by
  induction is generalizing bs with
  | nil => exact .inr (by simp)
  | cons i is ih =>
    cases bs with
    | nil => simp [probe]
    | cons b bs =>
      by_cases h : i = d
      · subst i; simp [probe,rank]
      have diff : d.val.val ≠ i.val.val := fun e => h (Subtype.ext (Fin.ext e.symm))
      simpa [probe,diff,rank,List.idxOf_cons,h,Ne.symm h] using ih bs

def run (b : Book n) (q : ℕ) : Option (Entry n) × List ℕ :=
  let t := divide (n^5) q q
  let d := divide t.1 q q
  let z := probe d.1 b.depths.entries b.entries.entries
  (z.1,t.2 ++ d.2 ++ z.2)

theorem correct (b : Book n) (hn : 513 ≤ n) (q : ℕ) (hq : Φ n ≤ q) :
    (run b q).1 = some (b.row (Book.select hn q hq)) ∧
    (run b q).2.length ≤ 10*q + 2*b.depths.size + 2 ∧
    ∀ i ∈ (run b q).2, i ≤ max (n^5) q := by
  have hq' : n ≤ q := (parameters hn hq).large.trans hq
  have hn' : 0 < n^5 := pow_pos (by omega) _
  obtain ⟨ht,_,bt,zt⟩ := divide_spec hn' (le_refl q)
  have hp : 0 < (divide (n^5) q q).1 := by
    rw [ht]
    by_contra! e
    have := (cutoff_le_iff hn').mp e
    simp at this
    omega
  obtain ⟨hd,dd,bd,zd⟩ := divide_spec hp (le_refl q)
  obtain ⟨bp,zp⟩ := probe_bill (divide (divide (n^5) q q).1 q q).1 b.depths.entries b.entries.entries
  refine ⟨?_,?_,?_⟩
  · let i := Book.select hn q hq
    simp only [run]
    rw [hd,ht]
    have eq := (probe_eq i b.depths.entries b.entries.entries).resolve_right
      (fun e => e (b.depths.covers i))
    refine eq.trans ?_
    exact List.getElem?_eq_getElem (show _ < b.entries.entries.length by
      rw [b.entries.len]; exact (addr b.depths i).isLt)
  · simp only [run,List.length_append,Schedule.size]
    omega
  · intro i hi
    simp only [run,List.mem_append] at hi
    have ht' := (divide_spec hn' (le_refl q)).2.1
    rcases hi with (hi|hi)|hi
    · exact zt _ hi
    · exact (zd _ hi).trans (by omega)
    · exact (zp _ hi).trans (by omega)

def charge (b : Book n) (q : ℕ) := ((run b q).2.map fun i => (i.log2+1)^2).sum

theorem charge_le (b : Book n) (hn : 513 ≤ n) (q : ℕ) (hq : Φ n ≤ q) :
    charge b q ≤ (10*q + 2*b.depths.size + 2) * ((max (n^5) q).log2+1)^2 := by
  obtain ⟨_,length,cap⟩ := correct b hn q hq
  refine le_trans ?_ (Nat.mul_le_mul_right _ length)
  unfold charge
  generalize (run b q).2 = xs at cap ⊢
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have small : x.log2 ≤ (max (n^5) q).log2 := by
      by_cases h : x = 0
      · simp [h]
      exact Nat.le_of_lt_succ ((Nat.log2_lt h).mpr
        ((cap _ (List.mem_cons_self ..)).trans_lt Nat.lt_log2_self))
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,one_mul,Nat.add_comm]
    exact Nat.add_le_add (ih fun i hi => cap i (List.mem_cons_of_mem _ hi))
      (Nat.pow_le_pow_left (Nat.succ_le_succ small) _)

theorem flattened_charge {C L : ℕ} {ρ : ℝ} (D : Catalog n C L ρ) (q : ℕ) (hq : Φ n ≤ q) :
    charge (flatten D) q ≤ (10*q + 2*(n^5+1) + 2) * ((max (n^5) q).log2+1)^2 := by
  have size : (flatten D).depths.size ≤ n^5+1 := by
    simp only [flatten,depths,Schedule.size]
    exact (List.length_filterMap_le _ _).trans_eq List.length_finRange
  exact (charge_le (flatten D) D.large q hq).trans (Nat.mul_le_mul_right _ (by omega))

end Lookup
end ThinMatmul.BudgetTransfer.Flat
