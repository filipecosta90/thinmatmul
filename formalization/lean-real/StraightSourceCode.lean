import StraightPlainSource
import StraightScript

/-! Execute one substitution from the cleared algebra programs.
The selected orders specify the source types. The Bézout coefficients, projection and narrow panel
are all computed inside the substitution. -/
set_option maxHeartbeats 500000
set_option maxRecDepth 5000
namespace ThinMatmul.IntegralPlain
open SmoothOrders Population SingleRun IntegralList IntegralAlgebra
open GroupedRect.Combine GroupedCopies IntegerGates Straight

variable {n d M I x y z u v : ℕ} {B : Budget}
local instance : DecidableEq (Target I x y z).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))

def chosen (a : Three n d M) : choices n → ℕ := Select.moduli (lengthAt n a.lists) n (2^maxBits n)
def indices (n : ℕ) := (Finset.univ : Finset (choices n)).sort (· ≤ ·)

variable (m : choices n → ℕ) (S : ∀ j, Source B I x y z (m j))
  (C : ∀ j, Batch (S j).list u v)

def weights := Select.coefficients m (fun j => (S j).exponent)
def pieces := (indices n).map fun j => (S j).piece (weights m S j)
def plain : Batch (merge (pieces m S)) u v := Source.fuse m S (weights m S) C (indices n)

variable (size : ∀ j, 0 < m j ∧ m j ≤ dim n)
    (one : ∑ j, ((m j ^ (S j).exponent : ℕ):ℤ)*weights m S j = 1)
    (small : ∀ j, (weights m S j).natAbs ≤ 2^bezoutBits n B)
  (good : ∀ j, (S j).Good (C j))

include size one small good in
theorem ready :
    Compiled n B (pieces m S) ∧ Plain (plain m S C).first.gates ∧
      Plain (plain m S C).right.gates ∧ Plain (plain m S C).decode.gates := by
  obtain ⟨x,y,z,_⟩ := Source.fuse_spec _ S (weights m S) C (indices n) size small good
  exact ⟨compile _ S size (weights m S) one small,x,y,z⟩

def attach {l A D E R T : ℕ} (p : Script A D E l)
    (size : ∀ j, 0 < m j ∧ m j ≤ dim n)
    (one : ∑ j, ((m j ^ (S j).exponent : ℕ):ℤ)*weights m S j = 1)
    (small : ∀ j, (weights m S j).natAbs ≤ 2^bezoutBits n B)
    (good : ∀ j, (S j).Good (C j))
    (hi : 0<I) (hx : 0<x) (hz : 0<z) (pu : 0<u) (pv : 0<v)
    (rows : R≤A*x*u) (inner : T≤D*y*v) (ha : 0<A) (hb : 0<D) (hc : 0<E) :
    Script R T (E*z) (l+1) :=
  let h := ready m S C size one small good
  .stage p (merge (pieces m S)) (plain m S C) h.1.exact_list h.2.1 h.2.2.1 h.2.2.2
    hi hx hz pu pv rows inner ha hb hc

theorem chosen_spec (a : Three n d M) (D : ∀ j, Source B I x y z (chosen a j))
    (hn : 513 ≤ n) (hm : M^2 ≤ n) (hd : n*r n*ell n ≤ d) (hu : d ≤ n^5) :
    (∀ j, 0 < chosen a j ∧ chosen a j ≤ dim n) ∧
    (∑ j, ((chosen a j ^ (D j).exponent : ℕ):ℤ)*weights (chosen a) D j = 1) ∧
    (∀ j, (weights (chosen a) D j).natAbs ≤ 2^bezoutBits n B) := by
  obtain ⟨spec,cap,_,coef⟩ := order_code a hn hm hd hu
  exact ⟨fun j => ⟨(spec j).1,cap j⟩,coef (fun j => (D j).exponent) B.exponent (fun j => (D j).power)⟩

end ThinMatmul.IntegralPlain
