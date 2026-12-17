import TrialRates

/-! Specialize to the exact transform-length set of a retained
page. The bit charge is uniform even for a rejected common multiple. -/
set_option autoImplicit false
set_option maxHeartbeats 630000
set_option maxRecDepth 5000
set_option cleanup.letToHave false
namespace ThinMatmul.BudgetTransfer.Flat.Sweep.Trial
open SmoothOrders SingleRun ShortListScale Population Cascade.Compile
variable {n N L : ℕ}


def axis (hn : 513 ≤ n) (i : PageIndex n N) (j : Fin (n+1)) :
    let a := script hn (depth i) j
    Axis (lengthAt n a.lists) (radius N) := by
  intro a
  have hd : n*r n*ell n ≤ depth i := by
    rw [mul_assoc];exact (depthIndex i).property
  have hu := Nat.le_of_lt_succ (depthIndex i).val.isLt
  have count := distinct_lengths (gs:=a.lists) hn (convolution n) fun _ hs =>
    (transform_cap a hn (by simp) hd hu hs).2
  have small := (room hn (depthIndex i).property (page_budget hn i)).1
  have le : ell n ≤ 8*N := by
    have := ell_small (show 257 ≤ n by omega)
    omega
  have len : (needed n a.lists).card ≤ 52*(8*N)*(8*N) :=
    count.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ small) le)
  refine ⟨(Finset.univ : Finset (needed n a.lists)).sort (· ≤ ·),fun i => by simp,?_,?_⟩
  · rw [Finset.length_sort,Finset.card_univ,Fintype.card_coe]
    exact len.trans (by dsimp only [radius];omega)
  intro x
  have lim : reservation n (lengthAt n a.lists x) ≤ 2*(8*N)^5 :=
    (tested (p:=0) hn i j).2.2.1 x
  exact (Nat.le_add_right _ _).trans (lim.trans (by dsimp only [radius];omega))

def forPrime (hn : 513 ≤ n) (i : PageIndex n N) (j : Fin (n+1)) (b : choices n) :
    Run ((metadata hn (depth i) L j).modulus b) (modulusFee (radius N)) := by
  have e := tested (p:=L) hn i j
  have sm := (room hn (depthIndex i).property (page_budget hn i)).1
  have big := big hn sm
  have pr := Nat.mem_primesLE.mp b.property
  have high := e.2.2.2 b
  have small : (8*N)^5 ≤ radius N := by dsimp only [radius];omega
  let a := script hn (depth i) j
  have eq : (metadata hn (depth i) L j).modulus b =
      Select.modulus (lengthAt n a.lists) n (2^maxBits n) b.val := by
    simp only [metadata,Header.modulus,get_record]
    rfl
  exact (modulus big (axis hn i j) pr.2 (pr.1.trans big.cutoff) (e.1.trans small)
    (eq ▸ high.2.1.trans small) (eq ▸ high.1)).cast eq.symm

end ThinMatmul.BudgetTransfer.Flat.Sweep.Trial
