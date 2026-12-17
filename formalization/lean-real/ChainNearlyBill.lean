import ChainHistory

/-! Increasing only the grade allowance of a packed history does not
change the depth, vector work or denominator bound of the chain. -/
namespace ThinMatmul.ChainRows
open PackedFourier (Ticket)
open Population (ell r)
noncomputable section
variable {n d M C : ℕ}

def loose (n M : ℕ) : Limit := ⟨n^M,n^M,n^M⟩

def freeStage (n M : ℕ) : Limit := ⟨n^M,0,n^M⟩

def charged (n d : ℕ) (p : ℕ → ℕ) (u : Limit) (ts : List Ticket) :=
  finish (bill (packing n d p (fun _ => u)) ts + wiring)

theorem grade_change (n d M : ℕ) (p : ℕ → ℕ) (ts : List Ticket) :
    let u := charged n d p (freeStage n M) ts
    let v := charged n d p (loose n M) ts
    v.steps = u.steps ∧ v.grade = u.grade + ts.length*n^M ∧ v.power = u.power := by
  let a := packing n d p (fun _ => freeStage n M)
  let b := packing n d p (fun _ => loose n M)
  have inner :
      (bill b ts).steps = (bill a ts).steps ∧
      (bill b ts).grade = (bill a ts).grade + ts.length*n^M ∧
      (bill b ts).power = (bill a ts).power := by
    induction ts with
    | nil => simp [bill]
    | cons t ts ih =>
      change (b t).steps + (bill b ts).steps = (a t).steps + (bill a ts).steps ∧
        (b t).grade + (bill b ts).grade =
          (a t).grade + (bill a ts).grade + (ts.length+1)*n^M ∧
        (b t).power + (bill b ts).power = (a t).power + (bill a ts).power
      have h : (b t).grade = (a t).grade + n^M := by
        let c := (columnCost n d p (PackedBranch.batches t.blocks)).grade
        change 1+1+(1+(c+n^M))+1 = 1+1+(1+(c+0))+1+n^M
        omega
      rw [h,Nat.succ_mul,ih.1,ih.2.1,ih.2.2]
      exact ⟨rfl,by omega,rfl⟩
  change 1+((bill b ts).steps+1+1) = 1+((bill a ts).steps+1+1) ∧
    1+((bill b ts).grade+1+1) = 1+((bill a ts).grade+1+1)+ts.length*n^M ∧
    0+((bill b ts).power+0+0) = 0+((bill a ts).power+0+0)
  omega

theorem linear_allowance (hn : 513 ≤ n) (hc : 2 ≤ C) : 2*(C*n) ≤ n^C := by
  induction C, hc using Nat.le_induction with
  | base => rw [sq]; nlinarith
  | succ j hj ih =>
    rw [pow_succ]
    have h : 2*((j+1)*n) ≤ n^j*2 := by rw [Nat.succ_mul]; nlinarith
    exact h.trans (Nat.mul_le_mul_left _ (by omega))

theorem extra_allowance {t : ℕ} (hn : 513 ≤ n) (hc : 2*(36*M+120100)+8 ≤ C/2)
    (length : t*ell n ≤ 9*r n) :
    2*(t*n^M*ell n) ≤ n^(C/2) := by
  have h := length.trans (Nat.mul_le_mul_left _ (Population.mesh_size (show 257 ≤ n by omega)).2.1)
  calc
    _ = 2*(t*ell n)*n^M := by ring
    _ ≤ 2*(9*n)*n^M := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
    _ ≤ n^2*n^M := Nat.mul_le_mul_right _ (by nlinarith)
    _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)

end
end ThinMatmul.ChainRows

namespace ThinMatmul.BudgetTransfer.Packed
open ChainRows IntegralAlgebra IntegralLayers Layer WindowPower
open Initial (matrixRows MatrixSlot)
open SmoothOrders (Reserved lengthAt maxBits needed commonBits paddedAt charge)
open PackedBranch (Group)
open PackedFourier (Ticket)
open SingleRun (Three transforms)
open ShortListScale (Φ)
open RunLoans (final)
open StoppedList (Input)
noncomputable section
variable {μ : ℕ} {plain : Bool}
variable {n d L M C Q p m : ℕ} {a : Three n d μ}
  (b : Packed L a plain) {w : needed n a.lists → ℕ}
  (R : Reserved n (2^maxBits n) (lengthAt n a.lists) p m w)
  (reader : Group.Reader (K R.1))

theorem nearly_paid (f : ℕ → ℕ)
    (order : let h := charge f
             ((transforms n a.lists).map h).sum + 2*d*(h (2^n)+h (2^(n+1))) ≤ 11620*(n*d))
    (hm : 1001 ≤ M) (hc : 2*(36*M+120100)+8 ≤ C/2) :
    let u := charged n d f (freeStage n M) b.tickets
    let v := charged n d f (loose n M) b.tickets
    Paid n d C (2^(M*d)) u ∧ v.steps = u.steps ∧
      v.grade*Population.ell n ≤ n^(C/2) ∧ v.power = u.power := by
  obtain ⟨ds,dg,dp⟩ := grade_change n d M f b.tickets
  have ok := b.chain_paid f order (fun _ => freeStage n M) hm hc
    (fun _ _ => ⟨le_rfl,Nat.zero_le _,le_rfl⟩)
  intro u v
  refine ⟨ok,ds,?_,dp⟩
  have hn := b.path.built.hn
  have len : b.tickets.length * Population.ell n ≤ 9*Population.r n := by
    have e : b.tickets.length = a.lists.length := by
      rw [← b.path.built.agrees,PackedFourier.trace,List.length_map]
      rfl
    rw [e]
    exact packing_length (by omega) a
  have h : u.grade*Population.ell n ≤ C/2*n := ok.grade
  have s := linear_allowance hn (show 2 ≤ C/2 by omega)
  have t := extra_allowance hn hc len
  change v.grade = u.grade + b.tickets.length*n^M at dg
  rw [dg,Nat.add_mul]
  omega

end
end ThinMatmul.BudgetTransfer.Packed
