import CatalogRun

/-! At depth three the search tries at most (8ab+1)^15 records.
A trial with 2^q too large is discarded before expanding any seed. -/
namespace ThinMatmul.Cascade.Compile
open ShortListScale BudgetTransfer
variable {L n q d a b h w u v m : ℕ} {ρ A : ℝ} {X Y Z : Type _}

def cross (l : List X) (r : List Y) (f : X → Y → Z) :=
  l.flatMap fun x => r.map (f x)

theorem length_cross (l : List X) (r : List Y) (f : X → Y → Z) :
    (cross l r f).length = l.length * r.length := by
  induction l with
  | nil => simp [cross]
  | cons a l ih =>
    unfold cross at *
    simp only [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons]
    ring

theorem mem_cross {l : List X} {r : List Y} {x : X} {y : Y}
    (f : X → Y → Z) (p : x ∈ l) (q : y ∈ r) : f x y ∈ cross l r f :=
  List.mem_flatMap.mpr ⟨x,p,List.mem_map.mpr ⟨y,q,rfl⟩⟩

def choices (m : ℕ) : List Entry :=
  let l := List.range (m+1)
  let r := l.filter fun j => 2^j ≤ m
  cross r (cross l (cross l (cross l l Prod.mk) Prod.mk) Prod.mk) Prod.mk

theorem choices_size (m : ℕ) : (choices m).length ≤ (m+1)^5 := by
  unfold choices
  simp only [length_cross,List.length_range]
  exact (Nat.mul_le_mul_right _ ((List.length_filter_le _ _).trans_eq List.length_range)).trans_eq
    (by ring)

theorem choices_mem (p : 2^q ≤ m) (x : u ≤ m) (y : v ≤ m) (i : h ≤ m) (j : w ≤ m) :
    (q,u,v,h,w) ∈ choices m := by
  have g := Nat.lt_two_pow_self.trans_le p
  refine mem_cross Prod.mk (List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),by simp [p]⟩)
    (mem_cross Prod.mk (List.mem_range.mpr (by omega)) (mem_cross Prod.mk
      (List.mem_range.mpr (by omega)) (mem_cross Prod.mk
        (List.mem_range.mpr (by omega)) (List.mem_range.mpr (by omega)))))

def trials : ℕ → ℕ → List (List Entry)
  | 0,_ => [[]]
  | d+1,m => cross (choices (2*m)) (trials d (2*m)) List.cons

theorem trials_size (d m : ℕ) : (trials d m).length ≤ (2^d*m+1)^(5*d) := by
  induction d generalizing m with
  | zero => simp [trials]
  | succ d ih =>
    rw [trials,length_cross,Nat.mul_succ,pow_add,mul_comm _ (_^5)]
    have e : 2^d*(2*m) = 2^(d+1)*m := by ring
    have le : 2*m ≤ 2^(d+1)*m := by
      rw [← e];exact Nat.le_mul_of_pos_left _ (by positivity)
    apply Nat.mul_le_mul ((choices_size _).trans
      (Nat.pow_le_pow_left (Nat.add_le_add_right le 1) _))
    rw [← e]; exact ih _

theorem trials_three (a b : ℕ) : (trials 3 (a*b)).length ≤ (8*(a*b)+1)^15 :=
  trials_size 3 _

end ThinMatmul.Cascade.Compile
