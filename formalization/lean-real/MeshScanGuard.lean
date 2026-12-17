import MeshScan

/-! Width of every integer used in the stack guards, including rejected
inputs. In particular the exponential guard charges the length of its
binary representation before comparing it with the budget. -/
set_option autoImplicit false
set_option maxHeartbeats 80000
set_option maxRecDepth 5400
namespace ThinMatmul.Aspect.Mesh
open Scale Straight WordRAM ShortListScale
open Population (ell r)
variable {n d M a b c : ℕ} {ad : Filtered 150001}

namespace GuardCost

open IntegerChoice (areaSum gainNumerator opposite)
open SingleRun (loan)
open MultiState (Leg)
variable {x y K H e i : ℕ} {t : Token}

def lane (M : ℕ) := (M+2)^120

def Sized (M e x : ℕ) := x ≤ (M+2)^e

theorem Sized.times (p : Sized M K x) (q : Sized M H y) : Sized M (K+H) (x*y) := by
  unfold Sized at *
  rw [pow_add]
  exact Nat.mul_le_mul p q

theorem Sized.plus (p : Sized M K x) (q : Sized M K y) : Sized M (K+1) (x+y) := by
  unfold Sized at *
  rw [pow_succ]
  have := Nat.mul_le_mul_left ((M+2)^K) (show 2≤M+2 by omega)
  omega

theorem Sized.power (p : Sized M K x) (i : ℕ) : Sized M (K*i) (x^i) :=
  (Nat.pow_le_pow_left p i).trans_eq (pow_mul _ _ _).symm

theorem Sized.more (p : Sized M K x) (q : K ≤ H) : Sized M H x :=
  le_trans (show x ≤ (M+2)^K from p) (Nat.pow_le_pow_right (by omega) q)

theorem fixed (h : x ≤ 2^K) : Sized M K x :=
  h.trans (Nat.pow_le_pow_left (by omega) _)

theorem sized_lane (p : Sized M K x) (h : K≤120) : x ≤ lane M := p.more h

theorem sized_bits (p : Sized M K x) (h : K≤120) : x ≤ 2^lane M :=
  (sized_lane p h).trans Nat.lt_two_pow_self.le

theorem ell_size (h : Sized M 2 n) : Sized M 3 (ell n) := by
  have a : (n-1).log2 ≤ n := (Nat.log2_le_self _).trans (Nat.sub_le ..)
  exact (show Sized M 2 _ from le_trans a h).plus (fixed (K:=2) (by decide))

theorem radix_size (h : Sized M 2 n) : Sized M 3 (r n) := by
  have first : r n ≤ 2^ell n :=
    Nat.pow_le_pow_right (by decide) (Population.level_ell n).1
  have factor : 2^((n-1).log2) ≤ (M+2)^2 := by
    by_cases w : n-1=0
    · rw [w];exact fixed (K:=2) (by decide)
    exact (Nat.log2_self_le w).trans ((Nat.sub_le _ _).trans h)
  unfold ell at first
  rw [pow_succ'] at first
  exact first.trans ((fixed (M:=M) (K:=1) (show 2≤2^1 by decide)).times
      (show Sized M 2 _ from factor))

theorem loan_size (h : Sized M 2 n) : Sized M 99 ((4*loan 300000 n)^3) := by
  have price := (fixed (M:=M) (K:=19) (show 300000≤2^19 by decide)).times
    ((radix_size h).times ((ell_size h).power 3))
  exact ((fixed (M:=M) (K:=2) (show 4≤2^2 by decide)).times price).power 3

theorem area_size (u : Sized M 2 a) (v : Sized M 2 b) (w : Sized M 2 c) :
    Sized M 24 ((areaSum a b c)^4) :=
  (((u.times v).plus (v.times w)).plus ((w.times u).more (by decide : 2+2 ≤ 2+2+1))).power 4

private theorem numerator (x y z : ℕ) (hx : Sized M 4 x) (hy : Sized M 4 y)
    (hz : Sized M 2 z) : Sized M 31 (324*z*(4*x*y)^2) := by
  have one := (fixed (M:=M) (K:=9) (show 324≤2^9 by decide)).times hz
  have two := (fixed (M:=M) (K:=2) (show 4≤2^2 by decide)).times hx
  have three := two.times hy
  have s := one.times (three.power 2)
  exact s

private theorem leg (u : Sized M 2 a) (v : Sized M 2 b) (w : Sized M 2 c)
    (i : Leg) : Sized M 4 (opposite a b c i) := by
  cases i <;> unfold opposite
  · exact u.times v
  · exact v.times w
  · exact w.times u

theorem shape_size (u : Sized M 2 a) (v : Sized M 2 b) (w : Sized M 2 c)
    (p : Sized M 2 n) (i : Leg) :
    Sized M 31 (324*n*(gainNumerator (opposite a b c) i)^2) := by
  unfold gainNumerator
  exact numerator _ _ _ (leg u v w _) (leg u v w _) p

def comparisons (t : Token) :=
  let n := t.i
  let d := t.j
  let f (i : Leg) := 324*n*(gainNumerator (opposite t.a t.b t.c) i)^2
  [t.tag,t.a,t.b,t.c,t.i,t.j,t.k,513,n*d,2^(n*d),(n+2)^2,n*r n*ell n,
    n^5,(4*loan 300000 n)^3,n^2,areaSum t.a t.b t.c ^ 4,f .x,f .y,f .z]

theorem comparisons_bits (h : t.Small (window M)) :
    (comparisons t).length = 19 ∧ ∀ v ∈ comparisons t, v ≤ 2^lane M := by
  obtain ⟨tag,u,v,w,p,q,r⟩ := h
  change Sized M 2 t.a at u
  change Sized M 2 t.b at v
  change Sized M 2 t.c at w
  change Sized M 2 t.i at p
  change Sized M 2 t.j at q
  have w₂ : 2≤(M+2)^2 := fixed (K:=2) (by decide)
  have direct : ∀ z ≤ window M, z ≤ 2^lane M :=
    fun z h => sized_bits (M:=M) (K:=2) h (by decide)
  have F := fun i => sized_bits (shape_size u v w p i) (by decide)
  have pow : 2^(t.i*t.j) ≤ 2^lane M :=
    Nat.pow_le_pow_right (by decide) (sized_lane (p.times q) (by decide))
  refine ⟨rfl,?_⟩
  simp only [comparisons,List.forall_mem_cons,List.not_mem_nil,false_implies,
    forall_const,and_true]
  exact ⟨direct _ tag,direct _ u,direct _ v,direct _ w,direct _ p,direct _ q,direct _ r,
    sized_bits (fixed (K:=10) (by decide)) (by decide),sized_bits (p.times q) (by decide),
    pow,sized_bits ((p.plus w₂).power 2) (by decide),
    sized_bits ((p.times (radix_size p)).times (ell_size p)) (by decide),
    sized_bits (p.power 5) (by decide),sized_bits (loan_size p) (by decide),
    sized_bits (p.power 2) (by decide),sized_bits (area_size u v w) (by decide),
    F .x,F .y,F .z⟩

end GuardCost

end ThinMatmul.Aspect.Mesh
