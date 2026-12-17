import ThinMatmul.SingleRunBudget

/-! The convolution lengths with multiplicities across all three runs.
A missing column on a particular leg contributes the neutral length one. -/
namespace ThinMatmul.SingleRun
open PackedHistory (Batch)
open PackedRestriction (Dimensions wireCount)
open Population (ell r)
variable {n d M : Nat}

def orders (P : Dimensions) (k : Nat) :=
  let axis := fun a => (List.range k).map (P a)
  axis 0 ++ axis 1 ++ axis 2

theorem orders_prod (P : Dimensions) (k : Nat) : (orders P k).prod = wireCount P k := by
  simp [orders,wireCount,Nat.mul_assoc]

def calls (n : Nat) (l : List Batch) := orders (out n l) (columns (radix n) l)

theorem call_prod (n : Nat) (l : List Batch) : (calls n l).prod ≤ price n l := by
  rw [calls,orders_prod]
  have h : ∀ a i, out n l a i ≤ 1 * PackedReserve.reserve n (out n l) a i := by
    intro a i
    rw [Nat.one_mul]
    exact Nat.le_add_right _ _
  have e := wire_bound h (columns (radix n) l)
  rw [Nat.one_pow,Nat.one_mul] at e
  have pos := price_positive n l
  unfold price PackedReserve.cost PackedRestriction.budget at *
  apply Nat.le_trans e
  apply Nat.le_mul_of_pos_left
  exact Nat.pos_of_ne_zero fun h => by rw [h,Nat.zero_mul] at pos; omega

def transforms (n : Nat) (gs : Lists) := gs.flatMap (calls n)

theorem calls_all (n : Nat) (gs : Lists) :
    (transforms n gs).length = integers n gs ∧
    (transforms n gs).prod ≤ (gs.map (price n)).prod := by
  induction gs with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons l gs ih =>
    have size : (calls n l).length = 3*columns (radix n) l := by
      simp [calls,orders]; omega
    change (calls n l ++ transforms n gs).length = 3*columns (radix n) l + integers n gs ∧
      (calls n l ++ transforms n gs).prod ≤ _
    rw [List.length_append,List.prod_append,List.map_cons,List.prod_cons,size,ih.1]
    exact ⟨rfl,Nat.mul_le_mul (call_prod n l) ih.2⟩

theorem order_budget (a : Three n d M) (hn : 257 ≤ n) (hm : M^2 ≤ n)
    (hd : n*r n*ell n ≤ d) (hu : d ≤ n^5) :
    (transforms n a.lists).length * ell n ≤ 27*d ∧
    (transforms n a.lists).prod ≤ 2^(10744*(n*d*ell n)) := by
  obtain ⟨len,prod⟩ := calls_all n a.lists
  rw [len]
  exact ⟨(three_counts a hn hm hd hu).1, Nat.le_trans prod (all_prices a hn hm hd hu)⟩

end ThinMatmul.SingleRun
