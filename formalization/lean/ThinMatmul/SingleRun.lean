import Std

/-!
# The three runs on one population

The first two lengths are the floors of d divided by n^(2/3) and
n^(1/3). Comparing cubes computes them using integers only. The last
run gets all remaining roots, including both rounding remainders.
-/
namespace ThinMatmul.SingleRun
variable {n d a b k c : Nat}

def floorCube (limit : Nat) : Nat → Nat
  | 0 => 0
  | m+1 => if (m+1)^3 ≤ limit then m+1 else floorCube limit m

theorem floorCube_spec (limit m : Nat) :
    let f := floorCube limit m
    f ≤ m ∧ f^3 ≤ limit ∧ (f = m ∨ limit < (f+1)^3) := by
  induction m with
  | zero => simp [floorCube]
  | succ m ih =>
    dsimp only
    rw [floorCube]
    split
    · exact ⟨Nat.le_refl _,by assumption,.inl rfl⟩
    · dsimp only at ih
      refine ⟨Nat.le_succ_of_le ih.1,ih.2.1,.inr ?_⟩
      rcases ih.2.2 with h | h
      · rw [h]; omega
      · exact h

def floorRatio (d c : Nat) := floorCube (d^3/c) d

theorem cube_le (h : a^3 ≤ b^3) : a ≤ b :=
  Nat.le_of_not_gt fun lt => Nat.not_le_of_gt (Nat.pow_lt_pow_left lt (by decide)) h

theorem ratio_spec (d : Nat) (hc : 0 < c) :
    let f := floorRatio d c
    f ≤ d ∧ f^3*c ≤ d^3 ∧ d^3 < (f+1)^3*c := by
  obtain ⟨small,lo,hi⟩ := floorCube_spec (d^3/c) d
  refine ⟨small,(Nat.le_div_iff_mul_le hc).mp lo,?_⟩
  dsimp only [floorRatio]
  rcases hi with e|e
  · rw [e]
    exact Nat.lt_of_lt_of_le (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide))
      (Nat.le_mul_of_pos_right _ hc)
  · exact (Nat.div_lt_iff_lt_mul hc).mp e

def first (n d : Nat) := floorRatio d (n^2)
def second (n d : Nat) := floorRatio d n
def last (n d : Nat) := 2*d - (first n d + second n d)
def sizes (n d : Nat) := [first n d,second n d,last n d]

structure Partition (n d : Nat) : Prop where
  pos : 0 < first n d
  next : first n d ≤ second n d
  half : 2*second n d ≤ d
  rest : d ≤ last n d
  total : first n d + second n d + last n d = 2*d

theorem partition (hn : 8 ≤ n) (hd : n ≤ d) : Partition n d := by
  have pos : 0 < n := by omega
  have fst : first n d ≤ d ∧ (first n d)^3*n^2 ≤ d^3 ∧ d^3 < (first n d+1)^3*n^2 :=
    ratio_spec d (Nat.pow_pos pos)
  have snd : second n d ≤ d ∧ (second n d)^3*n ≤ d^3 ∧ d^3 < (second n d+1)^3*n :=
    ratio_spec d pos
  have f : 0 < first n d := by
    by_cases h : first n d = 0
    · have impossible := fst.2.2
      simp [h] at impossible
      have low := Nat.le_trans (Nat.pow_le_pow_right pos (by decide : 2 ≤ 3))
        (Nat.pow_le_pow_left hd 3)
      omega
    · omega
  have order : first n d ≤ second n d := by
    by_cases h : first n d ≤ second n d
    · exact h
    have clash := Nat.mul_le_mul (Nat.pow_le_pow_left
      (show second n d+1 ≤ first n d by omega) 3) (Nat.le_self_pow (by decide : 2 ≠ 0) n)
    omega
  have half : 2*second n d ≤ d := by
    apply cube_le
    rw [Nat.mul_pow,Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul_left _ hn) snd.2.1
  exact ⟨f,order,half,by unfold last; omega,by unfold last; omega⟩

theorem total (hn : 8 ≤ n) (hd : n ≤ d) : (sizes n d).sum = 2*d := by
  simpa [sizes,Nat.add_assoc] using (partition hn hd).total

theorem members (hn : 8 ≤ n) (hd : n ≤ d) (mem : k ∈ sizes n d) :
    0 < k ∧ k ≤ 2*d := by
  obtain ⟨p,q,r,s,t⟩ := partition hn hd
  simp [sizes] at mem
  omega

theorem intervals (hn : 8 ≤ n) (hd : n ≤ d) :
    (List.range (2*d)).take (first n d) ++
      ((List.range (2*d)).drop (first n d)).take (second n d) ++
      (List.range (2*d)).drop (first n d + second n d) = List.range (2*d) ∧
    ((List.range (2*d)).take (first n d)).length = first n d ∧
    (((List.range (2*d)).drop (first n d)).take (second n d)).length = second n d ∧
    ((List.range (2*d)).drop (first n d + second n d)).length = last n d := by
  have eq := (partition hn hd).total
  refine ⟨?_,?_,?_,by simp [last]⟩
  · rw [List.append_assoc,← List.drop_drop,List.take_append_drop,List.take_append_drop]
  · simp [Nat.min_eq_left (show first n d ≤ 2*d by omega)]
  · rw [List.length_take,List.length_drop,List.length_range,Nat.min_eq_left (by omega)]

end ThinMatmul.SingleRun
