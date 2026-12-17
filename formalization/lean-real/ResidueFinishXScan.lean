import ResidueFinishXFrameFee
import GradeMeterActual

/-! A column form stores only the ordinary digit moduli. Recover all
its signed matrices by scanning the computed tower. At width one,
every candidate yields the very same digit, even if more than one
prime in the ambient modulus has exponent zero in that digit. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000
namespace ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
open Initial.Replay.GradeMeter (dims)
variable {M n : ℕ} {hm : 0 < M}

private theorem digit_ext {a b : Fourier.Digit (K hm)}
    (u : a.n = b.n) (v : a.z = b.z) (w : a.c = b.c) : a = b := by
  cases a
  cases b
  simp_all

private theorem order_one (x : Fourier.Digit (K hm)) (e : x.n = 1) : x.z = 1 := by
  have a := x.order
  rwa [e,Lean.Grind.Semiring.pow_one] at a

theorem same_digit {p q : Part M} (eq : p.size = q.size) :
    digit hm p = digit hm q := by
  by_cases big : 1 < p.size
  · rw [unique eq big]
  have pos : 0 < p.size := (digit hm p).pos
  have a := order_one (digit hm p) (show p.size = 1 by omega)
  have b := order_one (digit hm q) (show q.size = 1 by omega)
  exact digit_ext eq (a.trans b.symm) (by simp only [digit,eq])

def identify (hm : 0 < M) (w : ℕ) := (scan hm (min w M) (Nat.min_le_right w M)).out

theorem identified (hm : 0 < M) (p : Part M) :
    ∃ q, (identify hm p.size).1 = some q ∧ digit hm p = digit hm q := by
  have a : (identify hm p.size).1 = choose hm p.size := by
    unfold identify
    rw [(scan ..).ok,min_eq_left (Nat.le_of_dvd hm (divides hm p))]
  rw [a]
  unfold choose
  cases e : (options hm).find? (fun q => decide (q.size = p.size)) with
  | none => exact False.elim (by simpa using List.find?_eq_none.mp e p (member hm p))
  | some q =>
    have b := List.find?_some e
    have eq : q.size = p.size := of_decide_eq_true b
    exact ⟨q,rfl,same_digit eq.symm⟩

def factorize (hm : 0 < M) (ds : List ℕ) :=
  let pairs := ds.map (identify hm)
  (pairs.filterMap Prod.fst,(pairs.map Prod.snd).sum)

theorem factorize_fee (hm : 0 < M) (ds : List ℕ) :
    (factorize hm ds).2 ≤ ds.length*scanPrice M := by
  induction ds with
  | nil => simp [factorize]
  | cons w ds ih =>
    have h : (identify hm w).2 ≤ scanPrice M := (scan hm _ _).paid
    dsimp only [factorize] at ih ⊢
    rw [List.map_cons,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm (_*_)]
    exact Nat.add_le_add h ih

theorem factorize_eq (l : Axes hm) (q : ColumnX.Good n l) :
    axes hm (factorize hm (dims l)).1 = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨p,_,rfl⟩ := q a List.mem_cons_self
    obtain ⟨b,eb,same⟩ := identified hm p
    have z : (digit hm p).factor.rows.size = p.size := Schedule.size_fin _
    have e := ih (fun x h => q _ (List.mem_cons_of_mem _ h))
    simp only [factorize,dims,axes,List.map_cons,z, List.filterMap_cons,eb] at e ⊢
    rw [e,same]

end ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
