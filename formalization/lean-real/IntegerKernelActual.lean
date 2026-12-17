import IntegerKernelDigit

/-! Eliminate the proof-only disjunction in `ExactMethod` by two
computable tests: the direction, then whether the first leg is held.
The direction and size are taken directly from the stored frame. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5000
namespace ThinMatmul.IntegralAlgebra.Modular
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

def rightExpr (z : Method (K hm) j) (h : ExactMethod z) (w : ℕ)
    (y : SrcY z w) (x : DstY z w) := ((make z h w).1 y x).instr

def outExpr (z : Method (K hm) j) (h : ExactMethod z) (w : ℕ)
    (y : SrcZ z w) (x : DstZ z w) := ((make z h w).2 y x).instr

theorem right_eval (z : Method (K hm) j) (h : ExactMethod z) (w : ℕ)
    (y : SrcY z w) (x : DstY z w) :
    (rightExpr z h w y x).eval hm = right z w y x :=
  ((make z h w).1 y x).eval

theorem out_eval (z : Method (K hm) j) (h : ExactMethod z) (w : ℕ)
    (y : SrcZ z w) (x : DstZ z w) :
    (outExpr z h w y x).eval hm = out z w y x :=
  ((make z h w).2 y x).eval

theorem expr_size (z : Method (K hm) j) (h : ExactMethod z) (w : ℕ)
    (hN : 513 ≤ N) (small : j.p+1 ≤ N^2) :
    (∀ i k, (rightExpr z h w i k).size ≤ N^29 + 1) ∧
    (∀ i k, (outExpr z h w i k).size ≤ N^29 + 1) :=
  ⟨fun i k => ((make z h w).1 i k).size (cost_bound z hN small),
   fun i k => ((make z h w).2 i k).size (cost_bound z hN small)⟩

end ThinMatmul.IntegralAlgebra.Modular
