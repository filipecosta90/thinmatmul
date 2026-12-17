import TiltDirectNames
import TiltFactoryGuard

/-! Common register, dimension and traversal bounds at a guarded power.
The condition on the number of live arrays follows before powering. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
namespace ThinMatmul.BudgetTransfer.Flat
open ShortListScale IntegralPlain SmoothOrders RawPort Cascade.Compile
open SingleRun
open Population (ell ell_pos r)

variable {I x y k m n q t d C M u v D N L : ℕ} {ρ : ℝ}

theorem Entry.seven_copies (e : Entry n) (h : e.WideValid d C L M ρ)
    (hm : M^2 ≤ n) (hn : 513 ≤ n) (hl : 10504 ≤ L) (p : WideList.Parameters n (Φ n) q t d) :
    7 ≤ e.I := by
  obtain ⟨a,_,copies,_⟩ := h.origin
  rw [copies]
  obtain ⟨hd,hu⟩ := roots p
  have pos : 0 < d := p.positive.2.2
  have pow : 0 < r n*ell n := Nat.mul_pos (Nat.two_pow_pos _) (ell_pos _)
  let z := 2*L*d*(r n*ell n)*ell n
  have initial : 2^(21008*d*(r n*ell n)*ell n) ≤ 2^z := by
    apply Nat.pow_le_pow_right (by decide)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (by omega : 21008 ≤ 2*L)))
  have le : 2^z ≤ 2^(10264*d)*actualCopies L a :=
    (initial_copies a (by omega) hm hd hu initial).2
  have power : 10264*d+3 ≤ z := by
    refine le_trans ?_ ((Nat.le_mul_of_pos_right (2*L*d) pow).trans
      (Nat.le_mul_of_pos_right _ (ell_pos n)))
    have := Nat.mul_le_mul_right d hl
    rw [Nat.mul_assoc 2 L d]
    omega
  have v : 2^(10264*d)*7 ≤ 2^z := by
    refine le_trans ?_ (Nat.pow_le_pow_right (by decide) power)
    rw [pow_add]
    exact Nat.mul_le_mul_left _ (by decide)
  exact Nat.le_of_mul_le_mul_left (v.trans le) (Nat.two_pow_pos _)

def directBase (C D N : ℕ) := 2 + 2304*N + N^D + 6*N^(directDegree D C) + viewBase C D N

theorem directBase_poly (C D : ℕ) : Poly (directBase C D) := by
  let f := Poly.linear
  let c := Poly.constant
  have v : Poly (viewBase C D) :=
    ((((c 2).add ((c C).mul f)).add (f.power C)).add (f.power 2456)).add (regBound_poly C D)
  exact ((((c 2).add ((c 2304).mul f)).add (f.power D)).add
    ((c 6).mul (f.power _))).add v

structure ReadyDirect (a : Data I x y k m) (u v t P : ℕ) : Prop where
  up : 2 ≤ P
  copies : 7 ≤ I
  time : 2304*t ≤ P
  ii : I^t ≤ P
  xx : x^t ≤ P
  yy : y^t ≤ P
  kk : k^t ≤ P
  uu : u ≤ P
  vv : v ≤ P
  slots : a.s^t ≤ P
  rank : a.r^t ≤ P
  right : a.u ≤ P
  decode : a.v ≤ P

theorem Data.direct_guard (a : Data I x y k m)
    (hn : 513 ≤ n) (hm : M^2 ≤ n) (pos : 1 ≤ M)
    (p : WideList.Parameters n (Φ n) q t d) (s : Fits I x y k) (h : a.WideValid n d C M)
    (room : q ≤ u*v) (copies : 7 ≤ I) (fit : 2^(n*q) ≤ N) (hu : u ≤ N) (hv : v ≤ N)
    (sizes : I^t ≤ N^D ∧ x^t ≤ N^D ∧ y^t ≤ N^D)
    (loaded : Writing.Ready a (viewBase C D N)) :
    ReadyDirect a u v t (directBase C D N) ∧
    BudgetTransfer.emittedSize (a.wideSourceCode hn hm pos p s h) room ≤ directBase C D N := by
  obtain ⟨small,ht,_⟩ := guarded_power p fit
  let T := a.wideSourceCode hn hm pos p s h
  obtain ⟨extra,right,_,_⟩ := wide_source_bound I x y C hn hm p small hu hv sizes
  have rows : a.s^t ≤ N^(directDegree D C) := T.1.rows.trans extra
  have prod : a.r^t ≤ N^(directDegree D C) := T.1.terms.trans right
  have sk := (Nat.pow_le_pow_left (le_min_iff.mp s.fits).1 t).trans sizes.2.1
  have su := loaded.u
  have sv := loaded.v
  refine ⟨?_,(a.wide_streams hn hm pos p s h room small hu hv sizes).trans ?_⟩
  · unfold directBase
    exact ⟨by omega,copies,by omega,by omega,by omega,by omega,by omega,by omega,
      by omega,by omega,by omega,by omega,by omega⟩
  · unfold directBase
    omega

end ThinMatmul.BudgetTransfer.Flat
