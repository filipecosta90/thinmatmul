import KernelCostDigit

/-! Eliminate the proof-only disjunction in `ExactMethod` by two
computable tests: the direction, then whether the first leg is held.
The direction and size are taken directly from the stored frame. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5000
namespace ThinMatmul.IntegralAlgebra.Modular.Charge
open ReaderSwap (p)
open PackedBranch (Job)
open PackedBranch.Parallel
open LiveCap.Inventory (ExactMethod)
open Recover (right out SrcY SrcZ DstY DstZ)
variable {m N : ℕ} {hm : 0 < m} {j : Job}

private theorem opening (z : Method (K hm) j) (h : ExactMethod z) (e : z.second = false) :
    0 < j.r ∧ p false z.n = j.p+1 ∧ j.b = z.n*j.r ∧
    ∀ hr c w, z = Method.first (K hm) z.pos hr c w := by
  rcases h with ⟨n,hn,hr,c,w,rfl⟩ | ⟨_,n,hn,hr,c,w,rfl⟩ | ⟨_,n,hn,c,rfl⟩
  · exact ⟨hr,c,w,fun _ _ _ => rfl⟩
  · exact False.elim (Bool.noConfusion e)
  · exact False.elim (Bool.noConfusion e)

private theorem closing (z : Method (K hm) j) (h : ExactMethod z) (e : z.second ≠ false)
    (s : j.batch.held ≠ 0) :
    0 < j.r ∧ p true z.n = j.p+1 ∧ j.c = z.n*j.r ∧
    ∀ hr c w, z = Method.last (K hm) z.pos hr c w := by
  rcases h with ⟨n,hn,hr,c,w,rfl⟩ | ⟨_,n,hn,hr,c,w,rfl⟩ | ⟨t,n,hn,c,rfl⟩
  · exact (e rfl).elim
  · exact ⟨hr,c,w,fun _ _ _ => rfl⟩
  · exact (s t).elim

private theorem still (z : Method (K hm) j) (h : ExactMethod z) (e : z.second ≠ false)
    (s : j.batch.held = 0) :
    p true z.n = j.p+1 ∧ ∀ c, z = Method.held (K hm) z.pos c := by
  rcases h with ⟨n,hn,hr,c,w,rfl⟩ | ⟨t,n,hn,hr,c,w,rfl⟩ | ⟨_,n,hn,c,rfl⟩
  · exact (e rfl).elim
  · exact (t s).elim
  · exact ⟨c,fun _ => rfl⟩

def make (z : Method (K hm) j) (h : ExactMethod z) (w : ℕ) : DigitData z w := by
  by_cases e : z.second = false
  · have H := opening z h e
    exact (congrArg (fun z => DigitData z w) (H.2.2.2 H.1 H.2.1 H.2.2.1)).mpr
      (firstDigit z.pos H.1 H.2.1 H.2.2.1 w)
  by_cases s : j.batch.held = 0
  · have H := still z h e s
    exact (congrArg (fun z => DigitData z w) (H.2 H.1)).mpr (heldDigit z.pos H.1 w)
  have H := closing z h e s
  exact (congrArg (fun z => DigitData z w) (H.2.2.2 H.1 H.2.1 H.2.2.1)).mpr
    (lastDigit z.pos H.1 H.2.1 H.2.2.1 w)


theorem right_exact (z : Method (K hm) j) (h : ExactMethod z) (w : ℕ)
    (y : SrcY z w) (x : DstY z w) :
    ((make z h w).1 y x).raw.instr = Modular.rightExpr z h w y x :=
  ((make z h w).1 y x).exact_instr ((Modular.make z h w).1 y x)

theorem out_exact (z : Method (K hm) j) (h : ExactMethod z) (w : ℕ)
    (y : SrcZ z w) (x : DstZ z w) :
    ((make z h w).2 y x).raw.instr = Modular.outExpr z h w y x :=
  ((make z h w).2 y x).exact_instr ((Modular.make z h w).2 y x)

private theorem count {n : ℕ} {s : Bool} (hn : 513 ≤ N) (sm : p s n ≤ N^2) :
    columnPrice s n (ceiling s n + 3) ≤ 1994*N^10 := by
  have pos : 0 < N := by omega
  have le : n ≤ N^2 := (Nat.le_add_right ..).trans sm
  have top : 1 ≤ N^2 := Nat.pow_pos pos
  have two : N^2 ≤ N^4 := Nat.pow_le_pow_right pos (by decide)
  have four : N^4 ≤ N^6 := Nat.pow_le_pow_right pos (by decide)
  have six : N^6 ≤ N^10 := Nat.pow_le_pow_right pos (by decide)
  have a : n+1 ≤ 2*N^2 := by omega
  have d : quotientPrice s n 16 + 6 ≤ 28*N^2 := by unfold quotientPrice;omega
  have r : (n+1)*(quotientPrice s n 16 + 6) ≤ 56*N^4 :=
    (Nat.mul_le_mul a d).trans (le_of_eq (by ring))
  have row : rowPrice s n 16 ≤ 145*N^4 := by
    dsimp only [rowPrice,solvePrice]
    omega
  have q : p s n*(rowPrice s n 16+4) ≤ 149*N^6 :=
    (Nat.mul_le_mul sm (show rowPrice s n 16+4 ≤ 149*N^4 by omega)).trans
      (le_of_eq (by ring))
  have u : p s n*(rowPrice s n 16+3) ≤ 148*N^6 :=
    (Nat.mul_le_mul sm (show rowPrice s n 16+3 ≤ 148*N^4 by omega)).trans
      (le_of_eq (by ring))
  have v : restorePrice s n 16 ≤ 301*N^6 := by
    dsimp only [restorePrice]
    omega
  have w : inner n (ceiling s n+3)+2 ≤ 990*N^6 := by
    unfold inner ceiling solvePrice
    omega
  have z : (n+1)*p s n*(inner n (ceiling s n+3)+2) ≤ 1980*N^10 :=
    (Nat.mul_le_mul (Nat.mul_le_mul a sm) w).trans (le_of_eq (by ring))
  unfold columnPrice
  omega

theorem work_bound (z : Method (K hm) j) (hn : 513 ≤ N) (sm : j.p+1 ≤ N^2) :
    work z ≤ N^30 := by
  have n2 : 1994 ≤ N^2 := (show 1994 ≤ 513^2 by decide).trans (Nat.pow_le_pow_left hn 2)
  exact (count hn (z.count.le.trans sm)).trans ((Nat.mul_le_mul_right _ n2).trans
    (by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by decide)))


/-- Add an allowance U per visited node for addressing and slot arithmetic
to the actual number of bits read and written by signed arithmetic.
This applies to either output of make. -/
theorem traffic (z : Method (K hm) j) (hn : 513 ≤ N) (sm : j.p+1 ≤ N^2)
    {x : K hm} (q : Ticket (work z) x) (U : ℕ) :
    ∃ c, Ledger q.ops q.raw.val c ∧
      c + q.ops*U ≤ N^30*(3*(N^30+2)+U) := by
  obtain ⟨c,e⟩ := q.trace
  have bound := q.paid.trans (work_bound z hn sm)
  refine ⟨c,e,?_⟩
  rw [Nat.mul_add]
  exact Nat.add_le_add ((e.bits bound).trans (Nat.mul_le_mul_right _ bound))
    (Nat.mul_le_mul_right U bound)

end ThinMatmul.IntegralAlgebra.Modular.Charge
