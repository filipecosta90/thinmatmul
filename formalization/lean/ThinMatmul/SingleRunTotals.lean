import ThinMatmul.SingleRunCounts

/-! Total widths and numbers of packed integers for dyadic schedules. -/
namespace ThinMatmul.SingleRun
open Population (ell r ell_pos level_ell mesh_size)
open ThinMatmul.Dyadic (level)
open PackedHistory (Batch width)
open BlockVariance (groups parts parts_flat parts_count)
variable {n d M s j : Nat} {l : List Batch}

theorem charge {I : Type} {l : List I} {f : I → Nat} {p q : Nat}
    (h : ∀ i ∈ l, f i * p ≤ q) : (l.map f).sum * p ≤ l.length * q := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,Nat.add_mul,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih (fun j h' => h _ (List.mem_cons_of_mem _ h'))) (h _ List.mem_cons_self)

theorem flat_bound {I J : Type} {l : List I} {f : I → List J} {p : Nat}
    (h : ∀ i ∈ l, (f i).length ≤ p) : (l.flatMap f).length ≤ l.length*p := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih (fun j h' => h _ (List.mem_cons_of_mem _ h'))) (h _ List.mem_cons_self)

theorem max_width {p q : Nat} (h : ∀ b ∈ l, width (radix n) b*p ≤ q) :
    columns (radix n) l*p ≤ q := by
  induction l with
  | nil => simp [columns]
  | cons b l ih =>
    rw [columns]
    cases Nat.le_total (width (radix n) b) (columns (radix n) l) with
    | inl e => rw [Nat.max_eq_right e]; exact ih (fun j h' => h _ (List.mem_cons_of_mem _ h'))
    | inr e => rw [Nat.max_eq_left e]; exact h _ List.mem_cons_self

theorem ell_le_r (n : Nat) : ell n ≤ r n := by
  have h (k : Nat) : 2*k ≤ 2^k := by
    induction k with
    | zero => decide
    | succ k ih =>
      cases k with
      | zero => decide
      | succ k => rw [Nat.pow_succ]; omega
  exact Nat.le_trans (level_ell n).2 (h _)

def high (n : Nat) := parts (r n*ell n) ((List.range n).drop (level n))
def low (n : Nat) := (List.range n).take (level n)
def mesh (n : Nat) := groups n (level n) (r n*ell n)
def digits (n : Nat) (l : List Batch) := (l.map (width (radix n))).sum

theorem high_length (hn : 257 ≤ n) : (high n).length*ell n ≤ 2*r n := by
  have rp := (mesh_size hn).1
  have h : (high n).length*(r n*ell n) ≤ ((List.range n).drop (level n)).length + r n*ell n :=
    parts_count (Nat.mul_pos rp (ell_pos _)) _
  have size : n ≤ r n*r n := by
    rw [← Nat.pow_two]
    exact (ThinMatmul.Dyadic.level_bounds (by omega)).1
  have small := Nat.mul_le_mul_left (r n) (ell_le_r n)
  apply Nat.le_of_mul_le_mul_right _ rp
  rw [List.length_drop,List.length_range,Nat.mul_comm (r n) (ell n),← Nat.mul_assoc] at h
  rw [Nat.mul_comm (ell n)] at h
  rw [Nat.mul_assoc 2]
  omega

namespace Trace
variable (a : Trace s n M)

theorem lengths (j : Nat) :
    (a.interval j).length ≤ ThinMatmul.Dyadic.visits j (level n) * 6 := by
  have h : ∀ q ∈ (bandPairs n j).reverse, (a.pair q).length ≤ 6 :=
    fun q h => a.pair_length (band_mem (List.mem_reverse.mp h)).1
  simpa only [interval,List.length_reverse,bandPairs,ThinMatmul.Dyadic.band_length] using flat_bound h

theorem digits_interval (hn : 4 ≤ n) (hm : M^2 ≤ n) (hs : s ≤ 2*n^5) (j : Nat) :
    digits n (a.interval j) ≤ 6*s := by
  have h := charge (fun b h => (a.interval_width hn hm hs (j := j) (b := b) h).2)
  apply Nat.le_of_mul_le_mul_right _ (ThinMatmul.Dyadic.visits_pos j (level n))
  apply Nat.le_trans h
  apply Nat.le_trans (Nat.mul_le_mul_right _ (a.lengths _))
  exact Nat.le_of_eq (by ac_rfl)

theorem totals (hn : 4 ≤ n) (hm : M^2 ≤ n) (hs : s ≤ 2*n^5) (u : List Nat) :
    digits n (a.group u) ≤ u.length*(6*s) ∧ (a.group u).length ≤ u.length*(6*r n) := by
  suffices h : ∀ v : List Nat, digits n (v.flatMap a.interval) ≤ v.length*(6*s) ∧
      (v.flatMap a.interval).length ≤ v.length*(6*r n) by
    simpa only [group,List.length_reverse] using h u.reverse
  intro v
  induction v with
  | nil => simp [digits]
  | cons j v ih =>
    rw [List.flatMap_cons,List.length_cons,Nat.succ_mul v.length,Nat.succ_mul v.length,List.length_append,
      digits,List.map_append,List.sum_append]
    have len : (a.interval j).length ≤ 6*r n := by
      rw [Nat.mul_comm 6]
      exact Nat.le_trans (a.lengths _) (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _)))
    have total := a.digits_interval hn hm hs j
    unfold digits at *
    omega

theorem group_width (hn : 257 ≤ n) (hm : M^2 ≤ n) (hs : s ≤ 2*n^5)
    {u : List Nat} (h : u ∈ high n) : columns (radix n) (a.group u)*r n ≤ s := by
  apply max_width
  intro b hb
  obtain ⟨j,hj,hb⟩ := List.mem_flatMap.mp hb
  have hp : j ∈ ((List.range n).drop (level n)) := by
    rw [← parts_flat (Nat.mul_pos (mesh_size hn).1 (ell_pos n)) ((List.range n).drop (level n))]
    exact List.mem_flatten.mpr ⟨_,h,List.mem_reverse.mp hj⟩
  have bound : level n ≤ j := by
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp hp
    rw [List.getElem_drop,List.getElem_range] at e
    omega
  have e := (a.interval_width (by omega) hm hs hb).2
  rw [ThinMatmul.Dyadic.visits,Nat.min_eq_right bound] at e
  exact e

theorem low_width (hn : 257 ≤ n) (hm : M^2 ≤ n) (hs : s ≤ 2*n^5) :
    columns (radix n) (a.group (low n))*ell n ≤ s+ell n := by
  apply max_width
  intro b hb
  obtain ⟨j,_,hb⟩ := List.mem_flatMap.mp hb
  exact Nat.le_trans (width_final _ _) (Nat.add_le_add_right
    (a.interval_width (by omega) hm hs hb).1 _)

def widths (a : Trace s n M) := ((mesh n).map (fun u => columns (radix n) (a.group u))).sum

theorem total_width (hn : 257 ≤ n) (hm : M^2 ≤ n) (hs : s ≤ 2*n^5) :
    a.widths * ell n ≤ 3*s+ell n := by
  have hi := charge (l := high n) (f := fun u => columns (radix n) (a.group u))
    (fun _ h => a.group_width hn hm hs h)
  have lo := a.low_width hn hm hs
  let x := ((high n).map (fun u => columns (radix n) (a.group u))).sum
  have tail : x*ell n ≤ 2*s := by
    apply Nat.le_of_mul_le_mul_right _ (mesh_size hn).1
    rw [Nat.mul_right_comm]
    apply Nat.le_trans (Nat.mul_le_mul_right _ hi)
    rw [Nat.mul_right_comm,Nat.mul_right_comm 2]
    exact Nat.mul_le_mul_right _ (high_length hn)
  change (columns (radix n) (a.group (low n))+x)*ell n ≤ _
  rw [Nat.add_mul]
  omega

end Trace
end ThinMatmul.SingleRun
