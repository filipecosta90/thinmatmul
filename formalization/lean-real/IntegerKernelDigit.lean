import IntegerKernelTest
import RoutePlain
import LiveMapped

/-! Both possible directions and the held case evaluated on signed
integers. The common coefficient bound does not depend on the repetition
count, the dimensions of the polynomials or the localization. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6400
namespace ThinMatmul.IntegralAlgebra.Modular
open ReaderSwap
open PackedBranch (Job)
open PackedBranch.Parallel
open Recover (right out SrcY SrcZ DstY DstZ)
variable {m n N : ℕ} {hm : 0 < m} {j : Job}

def cost (z : Method (K hm) j) := kernelPrice z.second z.n (limit z.second z.n)

def DigitData (z : Method (K hm) j) (w : ℕ) :=
  (∀ y x, Raw (cost z) (right z w y x)) ×
  (∀ y x, Raw (cost z) (out z w y x))

def digit (z : Method (K hm) j) (w : ℕ)
    (put : Lifts (limit z.second z.n) z.split.lift)
    (get : Reads (limit z.second z.n) z.split.decode) :
    DigitData z w := by
  constructor
  · intro y x
    unfold right
    dsimp only
    rw [Recover.short_eq]
    apply columnBound
    · exact putBound _ _ put _
    · intro x h
      exact inputClass z.pos h
  · intro y x
    unfold out
    dsimp only
    rw [Recover.short_eq]
    apply columnBound
    · exact getBound _ _ get _
    · intro x h
      exact outputClass z.pos h

def firstDigit (hn : 0 < n) (hr : 0 < j.r) (count : p false n = j.p+1)
    (size : j.b = n*j.r) (w : ℕ) :
    DigitData (Method.first (K hm) hn hr count size) w := by
  rcases j with ⟨batch,sw,p,a,b,c,r,h⟩
  change b = n*r at size
  subst b
  apply digit
  · apply firstLift
    change c+a = a1 false n*r
    change ReaderSwap.p false n = p+1 at count
    rw [← count,ReaderSwap.p,Nat.add_mul] at h; omega
  · apply plainRead
    · exact Nat.lt_trans hn (apart hn)
    · change n*r+a ≤ ReaderSwap.p false n*r
      change ReaderSwap.p false n = p+1 at count
      rw [count]; omega
    · unfold limit; omega

def lastDigit (hn : 0 < n) (hr : 0 < j.r) (count : p true n = j.p+1)
    (size : j.c = n*j.r) (w : ℕ) :
    DigitData (Method.last (K hm) hn hr count size) w := by
  rcases j with ⟨batch,sw,p,a,b,c,r,h⟩
  change c = n*r at size
  subst c
  apply digit
  · apply plainIn
    unfold limit; omega
  · apply lastDecode
    change b+a = n*r
    change ReaderSwap.p true n = p+1 at count
    rw [← count,ReaderSwap.p,Nat.add_mul] at h
    change n*r+n*r = b+n*r+a at h; omega

def heldDigit (hn : 0 < n) (count : p true n = j.p+1) (w : ℕ) :
    DigitData (Method.held (K hm) hn count) w := by
  apply digit
  · apply plainIn
    unfold limit; omega
  · apply plainRead
    unfold limit; omega

theorem cost_bound (z : Method (K hm) j) (hN : 513 ≤ N) (small : j.p+1 ≤ N^2) :
    cost z ≤ 2^(N^29) :=
  VectorBranch.Routed.sizePrice hN (z.count.le.trans small)

end ThinMatmul.IntegralAlgebra.Modular
