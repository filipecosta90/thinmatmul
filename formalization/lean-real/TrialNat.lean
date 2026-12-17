import TrialScan
import RamWireBits

/-! Unary arithmetic suffices. Multiplication concatenates copies of
one input. A comparison with the product examines at most its length
plus one. For divisibility even a full scan of quotients is cheap. -/
set_option autoImplicit false
set_option maxHeartbeats 580000
namespace ThinMatmul.BudgetTransfer.Flat.Sweep.Trial
open Cascade.Compile SmoothOrders
variable {R r s t n l w k z : ℕ} {α β : Type}

open WordRAM.Flat.Physical (num num_size compare_spec)

def unitCost (R : ℕ) := 32*((R+2)*(R+2)+R+2)
def divCost (R : ℕ) := (R+1)*(unitCost R+2)+1

def product (i j : ℕ) := (List.replicate i (num j)).flatten

theorem product_size (i j : ℕ) : (product i j).length = i*j := by
  induction i with
  | zero => simp [product]
  | succ i hi =>
    unfold product at *
    rw [List.replicate_succ,List.flatten_cons,List.length_append,num_size,hi,Nat.succ_mul,Nat.add_comm]

def equalMul (i j k : ℕ) (hi : i ≤ R) (hj : j ≤ R) (hk : k ≤ R) :
    Run (decide (i*j=k)) (unitCost R) := by
  let xs := product i j
  let ys := num k
  let c := WordRAM.Flat.Physical.compare xs ys
  have h : xs = num (i*j) := by
    dsimp only [xs]
    induction i with
    | zero => simp [product,num]
    | succ i ih =>
      have add (m n : ℕ) : num (m+n) = num m ++ num n := by
        induction m with
        | zero => simp [num]
        | succ m h => rw [Nat.succ_add,num,h,num,List.cons_append]
      unfold product at ih ⊢
      rw [List.replicate_succ,List.flatten_cons,Nat.succ_mul,Nat.add_comm,add,ih (by omega)]
  refine ⟨(c.1,8*(i+xs.length+k+1)+c.2),?_,?_⟩
  · dsimp only [c,ys]
    apply Bool.eq_iff_iff.mpr
    rw [(compare_spec _ _).1,h,WordRAM.Flat.Physical.same_num,decide_eq_true_eq]
  · have cost : c.2 ≤ 4*(k+1) := by
      simpa only [c,ys,num_size] using (compare_spec xs ys).2
    have b : xs.length ≤ (R+2)*(R+2) := by
      rw [show xs.length=i*j from product_size i j]
      exact Nat.mul_le_mul (by omega) (by omega)
    unfold unitCost
    dsimp only
    omega

def divides (i j : ℕ) (hi : i ≤ R) (hj : j ≤ R) :
    Run (decide (i ∣ j)) (divCost R) := by
  let f := fun x => !(decide (i*x=j))
  let a := Run.all (List.range (j+1)) f (t:=unitCost R) (fun x hx =>
    let b := equalMul i x j hi ((Nat.le_of_lt_succ (List.mem_range.mp hx)).trans hj) hj
    ⟨(!b.out.1,b.out.2),by simp only [f,b.ok],b.paid⟩)
  refine ⟨(!a.out.1,a.out.2+1),?_,Nat.succ_le_succ (a.paid.trans
    (Nat.mul_le_mul_right _ (by rw [List.length_range];omega)))⟩
  have aux : i ∣ j ↔ ∃ x ≤ j, i*x=j := by
    constructor
    · rintro ⟨x,rfl⟩
      by_cases z : i = 0
      · exact ⟨0,by omega,by simp [z]⟩
      exact ⟨x,Nat.le_mul_of_pos_left _ (by omega),rfl⟩
    · rintro ⟨x,_,e⟩;exact ⟨x,e.symm⟩
  apply Bool.eq_iff_iff.mpr
  dsimp only
  rw [a.ok,decide_eq_true_eq,aux]
  simp [List.all_eq_false,f]

def capped (R x i : ℕ) := min (R+1) (x^i)

theorem cap_step (R x i : ℕ) :
    capped R x (i+1) = min (R+1) (capped R x i*x) := by
  unfold capped
  rw [pow_succ]
  by_cases ha : x^i ≤ R+1
  · rw [min_eq_right ha]
  rw [min_eq_left (by omega : R+1 ≤ x^i)]
  by_cases z : x = 0
  · simp [z]
  have h : R+1 ≤ (R+1)*x := Nat.le_mul_of_pos_right _ (by omega)
  exact (min_eq_left (h.trans (Nat.mul_le_mul_right x (by omega)))).trans (min_eq_left h).symm

def power (x i : ℕ) (hx : x ≤ R) : Run (capped R x i) (i*unitCost R+1) := by
  match i with
  | 0 => exact ⟨(1,1),by simp [capped],by simp⟩
  | i+1 =>
    let prev := power x i hx
    let m := product prev.out.1 x
    refine ⟨(min (R+1) m.length,prev.out.2+8*(prev.out.1+x+m.length+R+2)),?_,?_⟩
    · simp only [m,product_size,prev.ok,cap_step]
    · have b : prev.out.1 ≤ R+1 := by rw [prev.ok];exact min_le_left .. 
      have p : m.length ≤ (R+2)*(R+2) := by
        dsimp only [m];rw [product_size];exact Nat.mul_le_mul (by omega) (by omega)
      have := prev.paid
      dsimp only
      rw [Nat.succ_mul i]
      unfold unitCost at *
      omega

end ThinMatmul.BudgetTransfer.Flat.Sweep.Trial
