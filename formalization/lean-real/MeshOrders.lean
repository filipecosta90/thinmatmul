import MeshRoom
import TrialRates

/-! The common moduli and each transform order are selected by actual
bounded scans. Here the length set is taken from the supplied route. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
set_option cleanup.letToHave false
namespace ThinMatmul.Aspect.Mesh.Trace
open Scale SmoothOrders ShortListScale
open BudgetTransfer.Flat.Sweep
open Population (ell)
open Cascade.Compile (Poly)
variable {A n d C N : ℕ} {z : Size}
variable (u : Itinerary z C A n d) (p : Room C n d N)
attribute [local csimp] Engine.amount_eq Engine.stretch_eq

theorem range (N : ℕ) : N ≤ Trial.radius N := by simp only [Trial.radius];omega

def axis : Trial.Axis (lengthAt n (Loan.trace u.ts)) (Trial.radius N) := by
  refine ⟨(Finset.univ : Finset (needed n (Loan.trace u.ts))).sort (· ≤ ·),
    fun i => by simp,?_,?_⟩
  · rw [Finset.length_sort,Finset.card_univ,Fintype.card_coe]
    have ln : ell n ≤ N := ((BudgetTransfer.phi_bounds p.big).2.1.trans p.many).trans p.d_le
    have len := (p.lengths u).trans
      (Nat.mul_le_mul (Nat.mul_le_mul_left 52 p.n_le) ln)
    have a : N ≤ 8*N := by omega
    exact len.trans ((Nat.mul_le_mul (Nat.mul_le_mul_left 52 a) a).trans
      (by simp only [Trial.radius];omega))
  intro i
  have v := p.padding u (Select.binary n) i
  exact v.1.trans (v.2.trans (range _))

include p in
theorem big : Trial.Room n (Trial.radius N) := Trial.big p.big (by have := p.n_le;omega)

def modulus (i : choices n) :
    Trial.Run (Engine.moduli n (Loan.trace u.ts) i) (Trial.modulusFee (Trial.radius N)) := by
  have pr := Nat.mem_primesLE.mp i.property
  have h := p.selected u i
  exact Trial.modulus (big p) (axis u p) pr.2 (pr.1.trans (big p).cutoff)
    ((p.sizeCap u).trans (range N)) (h.2.trans (range N)) h.1

def padding (i : choices n) (j : needed n (Loan.trace u.ts)) :
    Trial.Run (Engine.padding n (Loan.trace u.ts) i j)
      (Trial.candidateFee (Trial.radius N) + Trial.orderFee (Trial.radius N)) := by
  have pr := Nat.mem_primesLE.mp i.property
  have cap := (p.sizeCap u).trans (range N)
  let a := Trial.commonOrder (big p) (axis u p) pr.2 (pr.1.trans (big p).cutoff) cap
  exact a.next (f:=fun x => Select.order n x (lengthAt n (Loan.trace u.ts) j))
    ((Nat.findGreatest_le _).trans cap)
    (fun _ hx => Trial.order (big p) ((axis u p).small j) hx)

def gather (i : choices n) :=
  let a := modulus u p i
  let b := (axis u p).ls.map (fun j => (padding u p i j).out)
  ((a.out.1,b.map Prod.fst),a.out.2 + (b.map Prod.snd).sum)

def primeCap (N : ℕ) :=
  Trial.modulusFee (Trial.radius N) + Trial.radius N * (2*Trial.modulusFee (Trial.radius N))

theorem primeCap_poly : Poly primeCap := by
  have m := Trial.modulus_poly Trial.radius_poly
  exact m.add (Trial.radius_poly.mul ((Poly.constant 2).mul m))

theorem gather_eq (i : choices n) :
    (gather u p i).1 = (Engine.moduli n (Loan.trace u.ts) i,
      (axis u p).ls.map (Engine.padding n (Loan.trace u.ts) i)) := by
  simp only [gather,Trial.Run.ok,List.map_map,Function.comp_def]

theorem gather_le (i : choices n) : (gather u p i).2 ≤ primeCap N := by
  let R := Trial.radius N
  have h : 1 ≤ R := by have := p.n_le;have := p.big;exact le_trans (by omega) (range N)
  have a : Trial.candidateFee R ≤ Trial.modulusFee R := by unfold Trial.modulusFee;omega
  have b : Trial.orderFee R ≤ Trial.modulusFee R := by
    have le : Trial.orderFee R ≤ Trial.dividesAllFee R :=
      (Nat.le_mul_of_pos_left _ h).trans ((Nat.mul_le_mul_left R
        (show Trial.orderFee R ≤ Trial.orderFee R+Trial.divCost R+2 by omega)).trans
          (Nat.le_add_right ..))
    exact (le.trans ((Nat.le_mul_of_pos_left _ h).trans
      (Nat.mul_le_mul_left R (show Trial.dividesAllFee R ≤ Trial.dividesAllFee R+4 by omega)))).trans
      (by unfold Trial.modulusFee;omega)
  refine Nat.add_le_add (modulus u p i).paid ?_
  simp only [List.map_map]
  refine le_trans (Cascade.Compile.sum_bounded _ _ ?_)
    (Nat.mul_le_mul_right _ (axis u p).short)
  intro j _
  exact (padding u p i j).paid.trans (by change Trial.candidateFee R + Trial.orderFee R ≤ 2*Trial.modulusFee R;omega)

end ThinMatmul.Aspect.Mesh.Trace
