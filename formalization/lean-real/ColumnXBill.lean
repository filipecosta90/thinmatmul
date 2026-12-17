import ColumnXProgram
import ChainWalk

/-! Bound the aggregate step count, grade budget and clearing exponent
of the column programs over all three runs, including the final wire. -/
namespace ThinMatmul.IntegralAlgebra.ColumnX
open Initial (radius reserve width)
open SpareCopies
open Population (ell)
open SingleRun.Spare (reserved)
open IntegralLayers (exponent raw)
open WindowPower (budget)
open PackedFourier.X (join join_onto)
noncomputable section
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m n D N b k : ℕ} {hm : 0 < m} {B S T : Type}

open SmoothOrders (Reserved needed lengthAt commonBits paddedAt)
open SingleRun (Three columns radix calls)
open PackedHistory (Batch)
open PackedBranch (Shapes)
open PackedFourier (Ticket)
variable {M H p : ℕ} {a : Three n D M} {ts : List Ticket}
  {F G : Shapes (2*D)} {w : needed n a.lists → ℕ}
  (b₀ : Prepared n D M a ts F G)
  (res : Reserved n H (lengthAt n a.lists) p m w)
  {l : List Batch} (hl : l ∈ a.lists)

open ChainRows (Limit)
open PackedBranch (batches)

open Population (r)
open SingleRun (Lists integers transforms)
open PackedFourier (trace)
open ChainRows (bill)


def total (n : ℕ) (f : ℕ → ℕ) (ls : Lists) :=
  ((transforms n ls).map (SmoothOrders.charge f)).sum

def turns (n D : ℕ) (f : ℕ → ℕ) (ls : Lists) :=
  (ls.map (fun l => rounds n D (count n f l))).sum

theorem total_cons (n : ℕ) (f : ℕ → ℕ) (l : List Batch) (ls : Lists) :
    total n f (l::ls) = count n f l + total n f ls := by simp [total,count,transforms]

theorem turns_le (n D : ℕ) (f : ℕ → ℕ) (ls : Lists) :
    turns n D f ls * (D*ell n^2) ≤ total n f ls + ls.length * (2*(D*ell n^2)) := by
  induction ls with
  | nil => simp [turns,total,transforms]
  | cons l ls ih =>
    rw [total_cons,List.length_cons,Nat.succ_mul,
      show turns n D f (l::ls) = rounds n D (count n f l)+turns n D f ls from rfl,Nat.add_mul]
    have := rounds_le n D (count n f l)
    omega

theorem groups (hn : 257 ≤ n) (a : Three n D M) : a.lists.length * ell n^2 ≤ 36*n := by
  have low : (SingleRun.mesh n).length * ell n ≤ 3*r n := by
    change ((SingleRun.high n).length+1)*ell n ≤ _
    rw [Nat.add_mul,one_mul]
    have := SingleRun.high_length hn
    have := SingleRun.ell_le_r n
    omega
  have one : (SingleRun.mesh n).length * ell n^2 ≤ 12*n := by
    rw [sq,← Nat.mul_assoc]
    have h := Nat.mul_le_mul low (SingleRun.ell_le_r n)
    rw [Nat.mul_assoc 3] at h
    have := (Population.mesh_size hn).2.2
    omega
  simp only [SingleRun.Three.lists,SingleRun.Trace.lists,List.length_append,List.length_map,
    List.length_reverse,Nat.add_mul]
  omega

theorem accounting (n D : ℕ) (f : ℕ → ℕ) (ts : List Ticket) :
    let z := bill (fee n D f) ts
    let l := trace ts
    let a := total n f l
    let u := turns n D f l
    z.steps = 6*a + 4*u + l.length + 1 ∧
    z.grade = (8*ell n+2)*u + l.length + 1 ∧
    z.power ≤ (6*a+2*u)*radius n + integers n l := by
  induction ts with
  | nil => simp [bill,ChainRows.wiring,trace,total,transforms,turns,integers]
  | cons t ts ih =>
    let l := batches t.blocks
    let a := total n f (trace ts)
    let u := turns n D f (trace ts)
    let c := count n f l
    let s := rounds n D c
    let z := bill (fee n D f) ts
    change z.steps = 6*a+4*u+(trace ts).length+1 ∧
      z.grade = (8*ell n+2)*u+(trace ts).length+1 ∧
      z.power ≤ (6*a+2*u)*radius n+integers n (trace ts) at ih
    dsimp only
    rw [show trace (t::ts) = l::trace ts from rfl,total_cons,
      show turns n D f (l::trace ts) = s+u from rfl,List.length_cons]
    change 6*c+4*s+1+z.steps = 6*(c+a)+4*(s+u)+((trace ts).length+1)+1 ∧
      (8*ell n+2)*s+1+z.grade = (8*ell n+2)*(s+u)+((trace ts).length+1)+1 ∧
      (6*c+2*s)*radius n+columns (radix n) l+z.power ≤
        (6*(c+a)+2*(s+u))*radius n+(3*columns (radix n) l+integers n (trace ts))
    rw [Nat.mul_add (8*ell n+2),show (6*(c+a)+2*(s+u))*radius n =
      (6*c+2*s)*radius n + (6*a+2*u)*radius n by ring]
    omega



include b₀ in
theorem bill_of_total (f : ℕ → ℕ) (order : total n f a.lists ≤ 11620*(n*D)) :
    let z := bill (fee n D f) ts
    z.steps ≤ 120000*n*D ∧ z.grade * ell n ≤ 120000*n ∧
      z.power ≤ 120000*n*D*radius n := by
  have hn : 257 ≤ n := le_trans (by decide) b₀.hn
  have hp := positive b₀
  have len := groups hn a
  let u := turns n D f a.lists
  have le : u*ell n^2 ≤ 11692*n := by
    apply Nat.le_of_mul_le_mul_right _ hp
    calc
      _ = u * (D*ell n^2) := by ring
      _ ≤ total n f a.lists + a.lists.length * (2*(D*ell n^2)) := turns_le ..
      _ = total n f a.lists + 2*(a.lists.length * ell n^2)*D := by ring
      _ ≤ 11620*(n*D) + 2*(36*n)*D :=
        Nat.add_le_add order (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ len))
      _ = _ := by ring
  have acc := accounting n D f ts
  dsimp only at acc
  rw [b₀.agrees] at acc
  obtain ⟨steps,grade,power⟩ := acc
  have e := Population.ell_pos n
  have eg : ell n ≤ n := (SingleRun.ell_le_r n).trans (Population.mesh_size hn).2.1
  have len1 : a.lists.length * ell n ≤ 36*n :=
    (Nat.le_mul_of_pos_right _ e).trans (by rw [Nat.mul_assoc,← sq]; exact len)
  have le1 : u * ell n ≤ 11692*n :=
    (Nat.le_mul_of_pos_right _ e).trans (by rw [Nat.mul_assoc,← sq]; exact le)
  have len0 : a.lists.length ≤ 36*n := (Nat.le_mul_of_pos_right _ e).trans len1
  have le0 : u ≤ 11692*n := (Nat.le_mul_of_pos_right _ e).trans le1
  have small : n ≤ n*D := Nat.le_mul_of_pos_right _ hp
  have smalld : D ≤ n*D := Nat.le_mul_of_pos_left _ (by omega)
  change turns n D f a.lists ≤ _ at le0
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [steps,Nat.mul_assoc 120000]
    omega
  · rw [grade,show ((8*ell n+2)*turns n D f a.lists+a.lists.length+1)*ell n =
      8*(u*ell n^2)+2*(u*ell n)+a.lists.length*ell n+ell n by dsimp [u];ring]
    omega
  · have h := narrow b₀
    have rpos : 0 < radius n := Nat.two_pow_pos _
    apply power.trans
    calc
      _ ≤ (6*total n f a.lists+2*turns n D f a.lists)*radius n+
          integers n a.lists * radius n := Nat.add_le_add_left (Nat.le_mul_of_pos_right _ rpos) _
      _ ≤ _ := by
        rw [← Nat.add_mul,Nat.mul_assoc 120000]
        exact Nat.mul_le_mul_right _ (by omega)

include b₀ in
theorem bill_bound (f : ℕ → ℕ)
    (order : let h := SmoothOrders.charge f
             ((transforms n a.lists).map h).sum + 2*D*(h (2^n)+h (2^(n+1))) ≤ 11620*(n*D)) :
    let z := bill (fee n D f) ts
    z.steps ≤ 120000*n*D ∧ z.grade * ell n ≤ 120000*n ∧
      z.power ≤ 120000*n*D*radius n :=
  bill_of_total b₀ f ((Nat.le_add_right _ _).trans order)

end
end ThinMatmul.IntegralAlgebra.ColumnX
