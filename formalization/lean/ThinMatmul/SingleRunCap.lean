import ThinMatmul.SingleRunOrders

/-! Each nontrivial convolution order is determined by its number of
digits and whether X reads. The same list of candidates covers every run. -/
namespace ThinMatmul.SingleRun
open Population (ell r ell_pos mesh_size level_ell)
open PackedHistory (Batch lengths)
variable {n d M s : Nat} {l : List Batch}

/-- True for a column whose longer input is the returned one. -/
def convolution (n k : Nat) (b : Bool) :=
  2^(40*ell n*k) +
    (if b then 2^(40*ell n*k+20*ell n) else 2^(40*ell n*k-20*ell n)) - 1

theorem Trace.group_size (a : Trace s n M) (hn : 257 ≤ n) (hm : M^2 ≤ n)
    (hs : s ≤ 2*n^5) (hl : l ∈ a.lists) : l.length ≤ 24*n*ell n := by
  obtain ⟨u,h,rfl⟩ := List.mem_map.mp hl
  have bound : u.length ≤ r n*ell n :=
    PackedPool.group_length (level_ell n).1 (ell_pos n) (List.mem_reverse.mp h)
  apply Nat.le_trans (a.totals (by omega) hm hs u).2
  calc
    _ ≤ (r n*ell n)*(6*r n) := Nat.mul_le_mul_right _ bound
    _ = 6*(r n*r n)*ell n := by ac_rfl
    _ ≤ 6*(4*n)*ell n := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (mesh_size hn).2.2)
    _ = 24*n*ell n := by rw [← Nat.mul_assoc 6]

theorem Three.group_size (a : Three n d M) (hn : 257 ≤ n) (hm : M^2 ≤ n)
    (hd : n*r n*ell n ≤ d) (hu : d ≤ n^5) (hl : l ∈ a.lists) : l.length ≤ 24*n*ell n := by
  have bound : n ≤ d := Nat.le_trans (Nat.le_mul_of_pos_right _ (mesh_size hn).1)
    (Nat.le_trans (Nat.le_mul_of_pos_right _ (ell_pos _)) hd)
  have eq := (partition (by omega) bound).total
  rcases List.mem_append.mp hl with h|h
  · rcases List.mem_append.mp h with h|h
    · exact a.a.group_size hn hm (by omega) h
    · exact a.b.group_size hn hm (by omega) h
  · exact a.c.group_size hn hm (by omega) h

theorem call_index (h : s ∈ calls n l) :
    ∃ (a : Fin 3) (i : Nat), s = out n l a i := by
  unfold calls orders at h
  dsimp only at h
  rcases List.mem_append.mp h with h|h
  · rcases List.mem_append.mp h with h|h
    · obtain ⟨i,_,eq⟩ := List.mem_map.mp h
      exact ⟨0,i,eq.symm⟩
    · obtain ⟨i,_,eq⟩ := List.mem_map.mp h
      exact ⟨1,i,eq.symm⟩
  · obtain ⟨i,_,eq⟩ := List.mem_map.mp h
    exact ⟨2,i,eq.symm⟩

theorem formula {a : Fin 3} {i : Nat} (h : out n l a i ≠ 1) :
    out n l a i = convolution n (lengths (radix n) l a i) (decide (a ≠ 0)) := by
  have ne : lengths (radix n) l a i ≠ 0 := fun e => h (empty_length e).2.2
  have left_eq : left n l a i = 2^(40*ell n*lengths (radix n) l a i) :=
    (Nat.pow_mul _ _ _).symm
  rw [out,PackedRestriction.plus,convolution,right,ite_eq_right ne,left_eq]
  by_cases ha : a = 0
  · simp only [ha,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,ite_false,ite_true]
  · simp only [ha,ne_eq,not_false_eq_true,decide_true,ite_false,ite_true,Nat.pow_add]

private theorem exp_bound {k : Nat} (hn : 0 < n) (h : k ≤ 24*n*ell n) :
    20*ell n+2+40*ell n*k ≤ 1000*n*(ell n)^2 := by
  have p := ell_pos n
  have h₁ : ell n ≤ n*(ell n)^2 := Nat.le_trans
    (Nat.le_self_pow (by decide : 2 ≠ 0) _) (Nat.le_mul_of_pos_left _ hn)
  have e := Nat.mul_le_mul_left (40*ell n) h
  rw [show 40*ell n*(24*n*ell n) = 960*(n*(ell n)^2) by
    rw [Nat.pow_two,show 960=40*24 by decide]; ac_rfl] at e
  rw [Nat.mul_assoc 1000]
  omega

theorem transform_cap (a : Three n d M) (hn : 513 ≤ n) (hm : M^2 ≤ n)
    (hd : n*r n*ell n ≤ d) (hu : d ≤ n^5) {s : Nat} (hs : s ∈ transforms n a.lists) :
    s ≤ 2^(1000*n*(ell n)^2) ∧
    (s ≠ 1 → ∃ k ≤ 24*n*ell n, ∃ b : Bool, s = convolution n k b) := by
  obtain ⟨l,h,mem⟩ := List.mem_flatMap.mp hs
  obtain ⟨x,i,rfl⟩ := call_index mem
  have size : lengths (radix n) l x i ≤ 24*n*ell n :=
    Nat.le_trans List.countP_le_length (a.group_size (by omega) hm hd hu h)
  refine ⟨?_,fun ne => ⟨_,size,_,formula ne⟩⟩
  have lo : out n l x i ≤ PackedReserve.reserve n (out n l) x i := Nat.le_add_right _ _
  apply Nat.le_trans (Nat.le_trans lo (bar_bound n l x i))
  rw [left,PackedRestriction.sizes,radix,← Nat.pow_mul,← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (exp_bound (by omega) size)

end ThinMatmul.SingleRun
