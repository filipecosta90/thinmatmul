import ThinMatmul.PolynomialSplit

/-! The two diagonal blocks in the revised Lemma B.1. The shifted
difference map U has p+1 input rows and p output rows. The proof works
over any abelian group, including the integers. -/
namespace ThinMatmul.BinarySplit
open Lean.Grind AddCommGroup AddCommMonoid ThinMatmul.PolynomialSplit
universe u
variable {K : Type u} [AddCommGroup K] {p n r s c : Nat}

def U (r : Nat) (f : Rows K (p+1)) : Rows K p :=
  fun j => f j.castSucc - shift r (f j.succ)

theorem tail_U (r : Nat) (f : Rows K (p+2)) :
    tail (U r f) = U r (tail f) := rfl

theorem U_add (r : Nat) (f g : Rows K (p+1)) :
    U r (f+g) = U r f + U r g := by
  funext i
  exact (congrArg (fun z => (f i.castSucc + g i.castSucc) - z)
    (shift_add r (f i.succ) (g i.succ))).trans (sub_pair ..)

theorem U_shift (r t : Nat) (f : Rows K (p+1)) :
    shiftRows t (U r f) = U r (shiftRows t f) := by
  funext i
  simp only [U,shiftRows,shift_sub,shift_comm t r]

theorem U_fits (r : Nat) {f : Rows K (p+1)} (h : Fits s f) : Fits (s+r) (U r f) :=
  fun i => ((h i.castSucc).mono (Nat.le_add_right _ _)).sub ((h i.succ).shifted (Nat.le_refl _))

theorem telescope (r : Nat) (f : Rows K (n+2)) :
    combine r n (U r f) = f 0 - shift ((n+1)*r) (f (Fin.last (n+1))) := by
  induction n with
  | zero => simp only [combine,U,Nat.zero_add,Nat.one_mul]; rfl
  | succ n ih =>
    rw [combine,tail_U,ih,shift_sub,shift_shift]
    have e : r+(n+1)*r = (n+2)*r := by rw [Nat.succ_mul (n+1),Nat.add_comm]
    rw [e]
    change (f 0 - shift r (f 1)) + (shift r (f 1) - _) = _
    rw [sub_eq_add_neg (shift r _),← add_assoc,sub_add_cancel,sub_eq_add_neg]; rfl

def backwards (r : Nat) : (p : Nat) → Rows K p → Poly K → Rows K (p+1)
  | 0, _, e => first 0 e
  | p+1, g, e =>
    let f := backwards r p (tail g) e
    cons (g 0 + shift r (f 0)) f

theorem U_backwards (r : Nat) (g : Rows K p) (e : Poly K) :
    U r (backwards r p g e) = g := by
  induction p with
  | zero => funext i; exact Fin.elim0 i
  | succ p ih =>
    funext i
    cases i using Fin.cases with
    | zero =>
      change (g 0 + shift r ((backwards r p (tail g) e) 0)) - _ = _
      exact add_sub_cancel
    | succ i => exact congrFun (ih (tail g)) i

theorem end_backwards (r : Nat) (g : Rows K p) (e : Poly K) :
    backwards r p g e (Fin.last p) = e := by
  induction p with
  | zero => rfl
  | succ p ih => exact ih (tail g)

theorem backwards_U (r : Nat) (f : Rows K (p+1)) :
    backwards r p (U r f) (f (Fin.last p)) = f := by
  induction p with
  | zero =>
    funext i
    rw [show i = 0 by omega]
    rfl
  | succ p ih =>
    rw [backwards,tail_U,show f (Fin.last (p+1)) = tail f (Fin.last p) from rfl,ih]
    change cons (f 0 - shift r (tail f 0) + shift r (tail f 0)) (tail f) = _
    rw [sub_add_cancel,cons_eta]

theorem forward_lengths {f : Rows K (p+1)} (h : Fits (s+r) (U r f))
    (h0 : Short s (f 0)) : Fits s f := by
  intro j
  induction j using Fin.induction with
  | zero => exact h0
  | succ i ih =>
    intro k hk
    have e := h i (k+r) (by omega)
    simp only [U,sub_at,shift,show r ≤ k+r by omega,ite_true,Nat.add_sub_cancel,
      ih (k+r) (by omega),sub_eq_add_neg,zero_add] at e
    exact (neg_eq_zero _).mp e

theorem injective (le : s ≤ (n+1)*r) {f g : Rows K (n+2)} (hf : Fits s f)
    (hg : Fits s g) (e : U r f = U r g) : f = g := by
  have t := congrArg (combine r n) e
  rw [telescope,telescope] at t
  have a : f (Fin.last (n+1)) = g (Fin.last (n+1)) := by
    funext i
    have h := congrFun t ((n+1)*r+i)
    simp only [sub_at,hf 0 ((n+1)*r+i) (by omega),hg 0 ((n+1)*r+i) (by omega),shift,
      show (n+1)*r ≤ (n+1)*r+i by omega,ite_true,Nat.add_sub_cancel_left,sub_eq_add_neg,zero_add] at h
    simpa only [neg_neg] using congrArg Neg.neg h
  exact (backwards_U r f).symm.trans (by rw [e,a,backwards_U])

end ThinMatmul.BinarySplit
