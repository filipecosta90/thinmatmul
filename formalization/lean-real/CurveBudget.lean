import CurveTable

/-! Only the per-batch rates, the root cap and the number of batches
enter the precision estimates. Here a move uses u as denominator. -/
set_option autoImplicit false
namespace ThinMatmul.Aspect.Splits
open SingleRun
open Population (ell r ell_pos level_ell mesh_size)
open ThinMatmul.Dyadic (level)
open PackedHistory (Batch width)
open BlockVariance (groups parts parts_flat parts_count)
noncomputable section
variable {n d s j I : ℕ} {l : List Batch}

namespace Table
variable (a : Table s n)

theorem interval_width (hs : s ≤ 2*n^5) {b : Batch} (h : b ∈ a.interval j) :
    b.s ≤ s ∧ width (radix n) b * ThinMatmul.Dyadic.visits j (level n) ≤ s := by
  obtain ⟨q,hq,h⟩ := List.mem_flatMap.mp h
  obtain ⟨_,lo⟩ := Trace.band_mem (List.mem_reverse.mp hq)
  obtain ⟨bound,k⟩ := a.bound h
  have rate : q.u*b.k ≤ b.s := by rw [k]; exact Nat.mul_div_le ..
  refine ⟨bound,Nat.le_trans ?_ (Nat.le_trans rate bound)⟩
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul lo (width_exchange (Nat.le_trans bound hs))

theorem lengths (j : Nat) :
    (a.interval j).length ≤ ThinMatmul.Dyadic.visits j (level n) * 6 := by
  have h : ∀ q ∈ (bandPairs n j).reverse, (a.pair q).length ≤ 6 :=
    fun q h => a.pair_length (Trace.band_mem (List.mem_reverse.mp h)).1
  simpa only [interval,List.length_reverse,bandPairs,Trace.bandPairs,ThinMatmul.Dyadic.band_length] using flat_bound h

theorem digits_interval (hs : s ≤ 2*n^5) (j : Nat) :
    digits n (a.interval j) ≤ 6*s := by
  have h := SingleRun.charge (fun b h => (a.interval_width hs (j := j) (b := b) h).2)
  apply Nat.le_of_mul_le_mul_right _ (ThinMatmul.Dyadic.visits_pos j (level n))
  apply Nat.le_trans h
  apply Nat.le_trans (Nat.mul_le_mul_right _ (a.lengths _))
  exact Nat.le_of_eq (by ac_rfl)

theorem totals (hs : s ≤ 2*n^5) (u : List Nat) :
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
    have total := a.digits_interval hs j
    unfold digits at *
    omega

theorem group_width (hn : 257 ≤ n) (hs : s ≤ 2*n^5)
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
  have e := (a.interval_width hs hb).2
  rw [ThinMatmul.Dyadic.visits,Nat.min_eq_right bound] at e
  exact e

theorem low_width (_hn : 257 ≤ n) (hs : s ≤ 2*n^5) :
    columns (radix n) (a.group (low n))*ell n ≤ s+ell n := by
  apply max_width
  intro b hb
  obtain ⟨j,_,hb⟩ := List.mem_flatMap.mp hb
  exact Nat.le_trans (width_final _ _) (Nat.add_le_add_right
    (a.interval_width hs hb).1 _)

def widths (a : Table s n) := ((mesh n).map (fun u => columns (radix n) (a.group u))).sum

theorem total_width (hn : 257 ≤ n) (hs : s ≤ 2*n^5) :
    a.widths * ell n ≤ 3*s+ell n := by
  have hi := SingleRun.charge (l := high n) (f := fun u => columns (radix n) (a.group u))
    (fun _ h => a.group_width hn hs h)
  have lo := a.low_width hn hs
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

theorem integer_eq : integers n a.lists = 3*a.widths := by
  rw [lists,integers,List.map_map,List.map_reverse,List.sum_reverse,widths]
  generalize mesh n = v
  induction v with
  | nil => simp
  | cons j v ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,Nat.mul_add,← ih]
    rfl

theorem aggregate (hn : 257 ≤ n)
    (hs : s ≤ 2*n^5) :
    integers n a.lists * ell n ≤ 9*s+3*ell n ∧
    moves a.lists ≤ n*(6*r n) ∧ totalDigits n a.lists ≤ n*(6*s) ∧
    a.lists.length ≤ n+2 := by
  have hσ := Nat.mul_pos (mesh_size hn).1 (ell_pos n)
  have e := BlockVariance.groups_flat hσ n (ThinMatmul.Dyadic.level n)
  have fit : (mesh n).reverse.flatten.length = n := by
    rw [List.length_flatten,List.map_reverse,List.sum_reverse,← List.length_flatten,mesh,e,
      List.length_range]
  refine ⟨?_,?_⟩
  · rw [a.integer_eq,Nat.mul_assoc]
    have := a.total_width hn hs
    omega
  have short : a.lists.length ≤ n+2 := by
    rw [lists,List.length_map,List.length_reverse,mesh,BlockVariance.groups,List.length_cons]
    have h := BlockVariance.parts_count hσ ((List.range n).drop (ThinMatmul.Dyadic.level n))
    rw [List.length_drop,List.length_range] at h
    have p := Nat.le_mul_of_pos_right n hσ
    by_cases e : (BlockVariance.parts (r n*ell n)
      ((List.range n).drop (ThinMatmul.Dyadic.level n))).length ≤ n+1
    · omega
    · have h' := Nat.mul_le_mul_right (r n*ell n)
        (show n+2 ≤ (BlockVariance.parts (r n*ell n)
          ((List.range n).drop (ThinMatmul.Dyadic.level n))).length by omega)
      rw [Nat.add_mul] at h'
      omega
  refine And.intro ?_ (And.intro ?_ short)
  all_goals
    unfold lists
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ (Nat.le_of_eq fit))
    generalize (mesh n).reverse = v
    induction v with
    | nil => simp [moves,totalDigits,digits]
    | cons j v ih =>
      have e := a.totals hs j
      simp only [List.flatten_cons,List.map_cons,List.length_append,Nat.add_mul,
        moves,totalDigits,digits,List.map_append,List.sum_append] at *
      omega

theorem each (_hn : 257 ≤ n)
    (hu : d ≤ n^5) (hs : s ≤ 2*d) (hl : l ∈ a.lists) :
    admissible n l ∧ digits n l ≤ r n*ell n*(12*d) := by
  obtain ⟨u,h,rfl⟩ := List.mem_map.mp hl
  have bound : s ≤ 2*n^5 := by omega
  constructor
  · intro b hb
    obtain ⟨j,_,h⟩ := List.mem_flatMap.mp hb
    exact Nat.le_trans (a.interval_width bound h).1
      (Nat.le_trans bound (radix_size n).2)
  · exact Nat.le_trans (a.totals bound u).1
      (Nat.mul_le_mul (PackedPool.group_length (level_ell n).1 (ell_pos n)
        (List.mem_reverse.mp h)) (by omega))

theorem group_size (hn : 257 ≤ n)
    (hs : s ≤ 2*n^5) (hl : l ∈ a.lists) : l.length ≤ 24*n*ell n := by
  obtain ⟨u,h,rfl⟩ := List.mem_map.mp hl
  have bound : u.length ≤ r n*ell n :=
    PackedPool.group_length (level_ell n).1 (ell_pos n) (List.mem_reverse.mp h)
  apply Nat.le_trans (a.totals hs u).2
  calc
    _ ≤ (r n*ell n)*(6*r n) := Nat.mul_le_mul_right _ bound
    _ = 6*(r n*r n)*ell n := by ac_rfl
    _ ≤ 6*(4*n)*ell n := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (mesh_size hn).2.2)
    _ = 24*n*ell n := by rw [← Nat.mul_assoc 6]

end Table

structure Plays (n d : ℕ) where
  a : Table (first n d) n
  b : Table (second n d) n
  c : Table (last n d) n

namespace Plays

def lists (a : Plays n d) := a.a.lists ++ a.b.lists ++ a.c.lists

theorem three_counts (a : Plays n d) (hn : 257 ≤ n)
    (hd : n*r n*ell n ≤ d) (hu : d ≤ n^5) :
    integers n a.lists * ell n ≤ 27*d ∧ moves a.lists * ell n ≤ 18*d ∧
    totalDigits n a.lists ≤ 12*(n*d) ∧ a.lists.length ≤ 4*d := by
  have bound : n ≤ d := Nat.le_trans (Nat.le_mul_of_pos_right _ (mesh_size hn).1)
    (Nat.le_trans (Nat.le_mul_of_pos_right _ (ell_pos _)) hd)
  have el := Population.ell_small hn
  have eq := (partition (by omega) bound).total
  have total := congrArg (n * ·) eq
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm n 2] at total
  have h₁ := a.a.aggregate hn (by omega)
  have h₂ := a.b.aggregate hn (by omega)
  have h₃ := a.c.aggregate hn (by omega)
  have m : moves a.lists ≤ 18*(n*r n) := by
    simp only [moves,lists,List.flatten_append,List.length_append,Nat.mul_left_comm n 6] at *
    omega
  have mm := Nat.mul_le_mul_right (ell n) m
  rw [Nat.mul_assoc 18] at mm
  refine ⟨?_,by omega,?_,?_⟩
  · simp only [lists,integers,List.map_append,List.sum_append,Nat.add_mul] at *
    omega
  · simp only [lists,totalDigits,digits,List.flatten_append,List.map_append,List.sum_append,
      Nat.mul_left_comm n 6] at *
    omega
  · rw [lists,List.length_append,List.length_append]
    omega

theorem each (a : Plays n d) (hn : 257 ≤ n)
    (hd : n*r n*ell n ≤ d) (hu : d ≤ n^5) (hl : l ∈ a.lists) :
    admissible n l ∧ digits n l ≤ r n*ell n*(12*d) := by
  have bound : n ≤ d := Nat.le_trans (Nat.le_mul_of_pos_right _ (mesh_size hn).1)
    (Nat.le_trans (Nat.le_mul_of_pos_right _ (ell_pos _)) hd)
  have eq := (partition (by omega) bound).total
  rcases List.mem_append.mp hl with h|h
  · rcases List.mem_append.mp h with h|h
    · exact a.a.each hn hu (by omega) h
    · exact a.b.each hn hu (by omega) h
  · exact a.c.each hn hu (by omega) h

theorem group_size (a : Plays n d) (hn : 257 ≤ n)
    (hd : n*r n*ell n ≤ d) (hu : d ≤ n^5) (hl : l ∈ a.lists) : l.length ≤ 24*n*ell n := by
  have bound : n ≤ d := Nat.le_trans (Nat.le_mul_of_pos_right _ (mesh_size hn).1)
    (Nat.le_trans (Nat.le_mul_of_pos_right _ (ell_pos _)) hd)
  have eq := (partition (by omega) bound).total
  rcases List.mem_append.mp hl with h|h
  · rcases List.mem_append.mp h with h|h
    · exact a.a.group_size hn (by omega) h
    · exact a.b.group_size hn (by omega) h
  · exact a.c.group_size hn (by omega) h

theorem total_loss (a : Plays n d) (hn : 257 ≤ n)
    (hd : n*r n*ell n ≤ d) (hu : d ≤ n^5) : loss n a.lists ≤ 10264*d := by
  obtain ⟨x,y,_,z⟩ := three_counts a hn hd hu
  rw [loss_eq]
  omega

theorem initial_copies (a : Plays n d) (hn : 257 ≤ n)
    (hd : n*r n*ell n ≤ d) (hu : d ≤ n^5)
    (start : 2^(21008*d*(r n*ell n)*ell n) ≤ I) :
    ready n I a.lists ∧ I ≤ 2^(10264*d)*SingleRun.run n I a.lists := by
  have m := total_loss a hn hd hu
  have h₁ : d ≤ d*(r n*ell n)*ell n := Nat.le_trans (Nat.le_mul_of_pos_right _
    (Nat.mul_pos (mesh_size hn).1 (ell_pos _))) (Nat.le_mul_of_pos_right _ (ell_pos _))
  let K := 10264*d + 40*ell n*(r n*ell n*(12*d))
  have room : ∀ l ∈ a.lists, price n l ≤ 2^K := by
    intro l h
    obtain ⟨small,bound⟩ := a.each hn hd hu h
    exact Nat.le_trans (price_bits small) (Nat.pow_le_pow_right (by decide) (Nat.add_le_add
      (Nat.le_trans (charge_member h) m) (Nat.mul_le_mul_left _ bound)))
  have init : 2^(loss n a.lists + K) ≤ I := by
    apply Nat.le_trans _ start
    apply Nat.pow_le_pow_right (by decide)
    have e : 40*ell n*(r n*ell n*(12*d)) = 480*(d*(r n*ell n)*ell n) := by
      rw [show 480=40*12 by decide]
      ac_rfl
    unfold K
    rw [e,Nat.mul_assoc 21008,Nat.mul_assoc 21008]
    omega
  obtain ⟨ok,h⟩ := paid (fun _ h => (a.each hn hd hu h).1) room init
  exact ⟨ok,Nat.le_trans h (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) m))⟩

end Plays
end
end ThinMatmul.Aspect.Splits
