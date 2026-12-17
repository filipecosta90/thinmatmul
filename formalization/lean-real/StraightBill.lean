import StraightTotalCost
import StraightWalk

namespace ThinMatmul.Aspect.Scale
open IntegralAlgebra
open Population (r ell ell_pos mesh_size)
open PackedBranch (batches Job)
open PackedHistory (Batch)
open SingleRun (moves integers columns radix)
open ShortListScale (Φ)
open ChainRows
open Loan (trace)
noncomputable section
variable {s : Size} {C A n d : ℕ}

private theorem depth_sum (l : List Batch) (h : ∀ b ∈ l, b.s ≤ 2*d) :
    VectorBranch.depth l ≤ 2*d*l.length := by
  unfold VectorBranch.depth
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,Nat.add_comm _ (2*d)]
    exact Nat.add_le_add (h b List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem bill_total (ts : List Loan)
    (fit : ∀ t ∈ ts, ∀ l ∈ t.blocks, ∀ j ∈ l, j.batch.s ≤ 2*d) :
    (bill n ts).steps ≤ 1+5*(trace ts).length+integers n (trace ts)+2*d*moves (trace ts) ∧
    (bill n ts).power ≤ integers n (trace ts) := by
  induction ts with
  | nil =>
    simp [bill,trace,moves,integers,wiring]
  | cons t ts ih =>
    let l := batches t.blocks
    have lim := depth_sum (d:=d) l (by
      intro b hb
      obtain ⟨u,hu,h⟩ := List.mem_flatMap.mp hb
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
      exact fit t List.mem_cons_self u hu j hj)
    obtain ⟨a,b⟩ := ih fun t ht => fit t (List.mem_cons_of_mem _ ht)
    have eq : trace (t::ts) = l :: trace ts := rfl
    rw [eq,List.length_cons]
    change ((1+1+(1+(3*columns (radix n) l+(1+VectorBranch.depth l)))+1)+
      (bill n ts).steps ≤ _) ∧ ((0+0+(0+(columns (radix n) l+0))+0)+(bill n ts).power ≤ _)
    rw [show moves (l::trace ts) = l.length+moves (trace ts) by simp [moves],Nat.mul_add (2*d) l.length,
      show integers n (l::trace ts) = 3*columns (radix n) l+integers n (trace ts) by simp [integers]]
    omega

def full (n d : ℕ) (ts : List Loan) : Limit :=
  (⟨2*d+4,4,2*d⟩ : Limit)+bill n ts+wiring

namespace Itinerary

theorem levels (u : Itinerary s C A n d) :
    (full n d u.ts).steps ≤ 6+49*d+36*d^2 ∧
    3*(full n d u.ts).power ≤ 87*d := by
  obtain ⟨a,b⟩ := bill_total (n:=n) (d:=d) u.ts
    (fun t h l g j f => (u.jobs t h l g j f).2)
  have mv := (Nat.le_mul_of_pos_right _ (ell_pos n)).trans u.moves
  have it := (Nat.le_mul_of_pos_right _ (ell_pos n)).trans u.integers
  have mv' := Nat.mul_le_mul_left (2*d) mv
  rw [show 2*d*(18*d) = 36*d^2 by ring] at mv'
  change 2*d+4+(bill n u.ts).steps+1 ≤ _ ∧ 3*(2*d+(bill n u.ts).power+0) ≤ _
  have := u.groups
  omega

theorem size_le (hn : 513 ≤ n) (hd : Φ n ≤ d) : n ≤ d :=
  le_trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos (mesh_size (n:=n) (by omega)).1 (ell_pos n))) hd

theorem jobs_fit (u : Itinerary s C A n d) (hn : 513 ≤ n) (hd : Φ n ≤ d) :
    Fits n (BodyColumns.width d) u.ts := by
  intro t ht l hl j hj
  have nle := size_le hn hd
  have pj := (u.jobs t ht l hl j hj).1
  have rn := (mesh_size (n:=n) (by omega)).2.1
  constructor
  · have big := (Nat.lt_two_pow_self (n:=3*d)).le
    have m : j.p+3 ≤ 2^(3*d) := le_trans (by omega) big
    refine (Nat.mul_le_mul m (show j.p+1 ≤ 2^(3*d) by omega)).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · have h : 4*n ≤ n^29 := by
      have t := Nat.pow_le_pow_right (n:=n) (by omega) (by decide : 2 ≤ 29)
      exact (show 4*n ≤ n^2 by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)).trans t
    exact le_trans (show 2*(j.p+1) ≤ n^29 by omega) (Nat.lt_two_pow_self).le

theorem cap_le (hn : 513 ≤ n) (hd : Φ n ≤ d) : capacity n ≤ BodyColumns.width d := by
  have nle := size_le hn hd
  have a : capacity n ≤ 2^(n+1)+2^(n+1) := Nat.add_le_add_left (Nat.div_le_self _ _) _
  rw [← Nat.mul_two,← pow_succ] at a
  exact a.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem cost (u : Itinerary s C A n d) (hn : 513 ≤ n) (hd : Φ n ≤ d) (R : ℕ) :
    2*R + R*(3*(BodyColumns.width d+1)*(full n d u.ts).steps) ≤ R*expense d^5 ∧
    3*(full n d u.ts).power ≤ expense d := by
  have nd := size_le hn hd
  obtain ⟨steps,power⟩ := u.levels
  have large : 4 ≤ expense d := by
    exact Nat.pow_le_pow_right (n:=2) (by decide) (show 2 ≤ 3000*d by omega)
  have dd : 6+49*d+36*d^2 ≤ expense d := by
    have one : 1 ≤ d := by omega
    calc
      _ ≤ 2^7*d^2 := by nlinarith
      _ ≤ 2^7*(2^d)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _)
      _ ≤ expense d := by rw [← pow_mul,← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have q : BodyColumns.width d+1 ≤ expense d := by
    have eq : BodyColumns.width d+1 ≤ 2^(1000*d+1)*2 := by
      unfold BodyColumns.width
      have := Nat.two_pow_pos (1000*d+1)
      omega
    rw [← pow_succ] at eq
    exact eq.trans (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨?_,power.trans (le_trans ?_ dd)⟩
  · rw [Nat.mul_comm 2 R,← Nat.mul_add]
    apply Nat.mul_le_mul_left
    let S := expense d
    have eq := Nat.mul_le_mul (Nat.mul_le_mul (show 3 ≤ S by omega) q) (steps.trans dd)
    have hlarge : 4 ≤ S := large
    change _ ≤ S*S*S at eq
    have t : S*S*S = S^3 := by ring
    have h : 2+S^3 ≤ S^5 := by
      have hz : 1 ≤ S^3 := Nat.one_le_pow _ _ (by omega)
      rw [show (5:ℕ) = 3+2 from rfl,pow_add]
      nlinarith [Nat.mul_le_mul_left (S^3) (show 4 ≤ S^2 by nlinarith)]
    rw [t] at eq
    exact (Nat.add_le_add_left eq _).trans h
  · nlinarith

end Itinerary
end
end ThinMatmul.Aspect.Scale
