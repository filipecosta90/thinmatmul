import ThinMatmul.SingleRunTotals

/-! All three runs, with the short group at the end of each one. -/
namespace ThinMatmul.SingleRun
open Population (ell r ell_pos mesh_size)
open PackedHistory (Batch)
variable {n d M s : Nat}

abbrev Lists := List (List Batch)
def integers (n : Nat) (gs : Lists) := (gs.map (fun l => 3*columns (radix n) l)).sum
def moves (gs : Lists) := gs.flatten.length
def totalDigits (n : Nat) (gs : Lists) := digits n gs.flatten

def Trace.lists (a : Trace s n M) : Lists := (mesh n).reverse.map a.group

theorem Trace.integer_eq (a : Trace s n M) : integers n a.lists = 3*a.widths := by
  rw [lists,integers,List.map_map,List.map_reverse,List.sum_reverse,widths]
  generalize mesh n = v
  induction v with
  | nil => simp
  | cons j v ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,Nat.mul_add,← ih]
    rfl

theorem Trace.aggregate (a : Trace s n M) (hn : 257 ≤ n) (hm : M^2 ≤ n)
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
    have := a.total_width hn hm hs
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
      have e := a.totals (by omega) hm hs j
      simp only [List.flatten_cons,List.map_cons,List.length_append,Nat.add_mul,
        moves,totalDigits,digits,List.map_append,List.sum_append] at *
      omega

structure Three (n d M : Nat) where
  a : Trace (first n d) n M
  b : Trace (second n d) n M
  c : Trace (last n d) n M

def Three.lists (a : Three n d M) := a.a.lists ++ a.b.lists ++ a.c.lists

theorem three_counts (a : Three n d M) (hn : 257 ≤ n) (hm : M^2 ≤ n)
    (hd : n*r n*ell n ≤ d) (hu : d ≤ n^5) :
    integers n a.lists * ell n ≤ 27*d ∧ moves a.lists * ell n ≤ 18*d ∧
    totalDigits n a.lists ≤ 12*(n*d) ∧ a.lists.length ≤ 4*d := by
  have bound : n ≤ d := Nat.le_trans (Nat.le_mul_of_pos_right _ (mesh_size hn).1)
    (Nat.le_trans (Nat.le_mul_of_pos_right _ (ell_pos _)) hd)
  have el := Population.ell_small hn
  have eq := (partition (by omega) bound).total
  have total := congrArg (n * ·) eq
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm n 2] at total
  have h₁ := a.a.aggregate hn hm (by omega)
  have h₂ := a.b.aggregate hn hm (by omega)
  have h₃ := a.c.aggregate hn hm (by omega)
  have m : moves a.lists ≤ 18*(n*r n) := by
    simp only [moves,Three.lists,List.flatten_append,List.length_append,Nat.mul_left_comm n 6] at *
    omega
  have mm := Nat.mul_le_mul_right (ell n) m
  rw [Nat.mul_assoc 18] at mm
  refine ⟨?_,by omega,?_,?_⟩
  · simp only [Three.lists,integers,List.map_append,List.sum_append,Nat.add_mul] at *
    omega
  · simp only [Three.lists,totalDigits,digits,List.flatten_append,List.map_append,List.sum_append,
      Nat.mul_left_comm n 6] at *
    omega
  · rw [Three.lists,List.length_append,List.length_append]
    omega

end ThinMatmul.SingleRun
