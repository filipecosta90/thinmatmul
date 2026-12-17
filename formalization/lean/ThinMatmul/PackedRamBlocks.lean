import ThinMatmul.PackedRamSizes

/-!
# Greedy addition and subtraction blocks

Place consecutive whole coefficients in one block until the next
would exceed the width. Working from the high end makes insertion
a single inspection of the first pending block.
-/
namespace ThinMatmul.PackedRam
variable {w C : Nat}

def insert (w x : Nat) : List (List Nat) → List (List Nat)
  | [] => [[x]]
  | b :: l => if x+b.sum ≤ w then (x::b)::l else [x]::b::l

def greedy (w : Nat) : List Nat → List (List Nat)
  | [] => []
  | x :: l => insert w x (greedy w l)

def Good (w : Nat) (l : List (List Nat)) : Prop :=
  ∀ b ∈ l, b.sum ≤ w ∨ ∃ x, b = [x] ∧ w < x

def Separated (w : Nat) : List (List Nat) → Prop
  | [] | [_] => True
  | a :: b :: l => w < a.sum + b.sum ∧ Separated w (b :: l)

theorem insert_sep (x : Nat) (l : List (List Nat)) (h : Separated w l) :
    Separated w (insert w x l) := by
  cases l with
  | nil => trivial
  | cons a l =>
    rw [insert]
    split
    · cases l with
      | nil => trivial
      | cons b l =>
        obtain ⟨lo,rest⟩ := h
        exact ⟨by rw [List.sum_cons]; omega,rest⟩
    · exact ⟨by simp; omega,h⟩

theorem insert_good (x : Nat) (l : List (List Nat)) (h : Good w l) :
    Good w (insert w x l) := by
  have sing : [x].sum ≤ w ∨ ∃ y, [x] = [y] ∧ w < y := by simp; omega
  intro b hb
  cases l with
  | nil => simp [insert] at hb; exact hb.symm ▸ sing
  | cons a l =>
    rw [insert] at hb
    split at hb
    · rcases List.mem_cons.mp hb with rfl|e
      · exact .inl (by rw [List.sum_cons]; assumption)
      · exact h b (List.mem_cons_of_mem _ e)
    · rcases List.mem_cons.mp hb with rfl|e
      · exact sing
      · exact h b e

theorem greedy_spec (w : Nat) (l : List Nat) :
    (greedy w l).flatten = l ∧ Good w (greedy w l) ∧ Separated w (greedy w l) := by
  induction l with
  | nil => exact ⟨rfl,by simp [greedy,Good],by trivial⟩
  | cons x l ih =>
    rw [greedy]
    refine ⟨?_,insert_good _ _ ih.2.1,insert_sep _ _ ih.2.2⟩
    have h (a : List (List Nat)) : (insert w x a).flatten = x :: a.flatten := by
      cases a with
      | nil => rfl
      | cons b a => rw [insert]; split <;> simp
    rw [h,ih.1]

theorem count_separated : ∀ l : List (List Nat), Separated w l →
    l.length * w ≤ 2*l.flatten.sum + w
  | [], _ => by simp
  | [a], _ => by simp
  | a :: b :: l, h => by
    obtain ⟨h₁,h₂⟩ := h
    have h₃ : Separated w l := by
      cases l with
      | nil => trivial
      | cons b l => exact h₂.2
    have h₄ := count_separated l h₃
    simp only [List.length_cons,List.flatten_cons,List.sum_append,Nat.succ_mul]
    omega

theorem greedy_bound (hw : 0 < w) (l : List Nat) (small : l.sum ≤ C*w) :
    (greedy w l).length ≤ 2*C + 1 := by
  obtain ⟨eq,_,sep⟩ := greedy_spec w l
  have h := count_separated _ sep
  rw [eq] at h
  apply Nat.le_of_mul_le_mul_right _ hw
  rw [Nat.succ_mul,Nat.mul_assoc]
  omega

/-- Each short block uses two operation tables, with at most 2^(2*w)
entries per table. A long singleton uses direct arithmetic. -/
def addEntries (w : Nat) (l : List Nat) :=
  ((greedy w l).map (fun b => if b.sum ≤ w then 2*2^(2*b.sum) else 0)).sum

theorem add_bound (hw : 0 < w) (l : List Nat) (small : l.sum ≤ C*w) :
    addEntries w l ≤ (2*C+1)*(2*2^(2*w)) := by
  have bound (b : List Nat) :
      (if b.sum ≤ w then 2*2^(2*b.sum) else 0) ≤ 2*2^(2*w) := by
    split
    · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    · exact Nat.zero_le _
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (greedy_bound hw l small))
  unfold addEntries
  induction greedy w l with
  | nil => simp
  | cons b l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul l.length,Nat.add_comm _ (2*2^(2*w))]
    exact Nat.add_le_add (bound b) ih

end ThinMatmul.PackedRam
