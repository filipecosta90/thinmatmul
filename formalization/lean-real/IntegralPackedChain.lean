import IntegralPacked
import OrderSupply
import ThinMatmul.PackedFourierTarget
import ThinMatmul.PowerIdentity

/-! The three-run contraction over the localized Fourier ring.
The entire job sequence and all four terminal dimensions are shared
by the different choices of transform orders. -/
namespace ThinMatmul.IntegralAlgebra
open MultiTensor SmoothOrders PackedFourier
open PackedBranch (Shapes Dots config)
open Population (ell r)
open SingleRun (Three Lists transforms calls columns radix)
open PackedHistory (Batch)
open StoppedList (Input)
open Layer IntegralLayers
noncomputable section
attribute [local instance] Lean.Grind.Semiring.natCast

variable {n d M m p H A I x y k : ℕ} {gs : Lists} {a : Three n d M}
  {ts : List Ticket} {F G : Shapes (2*d)} {w : needed n gs → ℕ}

def hom (hm : 0 < m) : Copies.Hom ℤ (K hm) where
  map x := (extension hm).h.map ((tower m).D.embed x)
  one := by rw [(tower m).D.embed_one,(extension hm).h.one]
  add x y := by rw [(tower m).D.embed_add,(extension hm).h.add]
  mul x y := by rw [(tower m).D.mul,(extension hm).h.mul]

theorem call_length {l : List Batch} (hit : l ∈ gs) (a : Fin 3)
    {i : ℕ} (hi : i < columns (radix n) l) :
    SingleRun.out n l a i ∈ transforms n gs := by
  refine List.mem_flatMap.mpr ⟨l,hit,?_⟩
  simp only [calls,SingleRun.orders,List.mem_append,List.mem_map]
  have h : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  rcases h with rfl|rfl|rfl
  · exact .inl (.inl ⟨i,List.mem_range.mpr hi,rfl⟩)
  · exact .inl (.inr ⟨i,List.mem_range.mpr hi,rfl⟩)
  · exact .inr ⟨i,List.mem_range.mpr hi,rfl⟩

theorem cap_order (R : Reserved n H (lengthAt n gs) p m w) {t : ℕ}
    (ht : t ∈ needed n gs ∨ t = 1) :
    t ≤ paddedAt w t ∧ paddedAt w t ≤ reservation n t ∧ paddedAt w t ∣ m := by
  by_cases h : t ∈ needed n gs
  · rw [paddedAt,dite_eq_left h]
    exact R.2.2.2.1 ⟨t,h⟩
  · rw [paddedAt,dite_eq_right h,ht.resolve_left h]
    exact ⟨le_rfl,Nat.le_add_right _ _,one_dvd _⟩

def padded_group (R : Reserved n H (lengthAt n gs) p m w)
    (l : List Batch) (hit : l ∈ gs) : Orders (K R.1) n l := by
  let P : PackedRestriction.Dimensions := fun a i => paddedAt w (SingleRun.out n l a i)
  have spec (a : Fin 3) (i : ℕ) (hi : i < columns (radix n) l) :
      SingleRun.out n l a i ≤ P a i ∧
      P a i ≤ reservation n (SingleRun.out n l a i) ∧ P a i ∣ m := by
    apply cap_order R
    by_cases trivial : SingleRun.out n l a i = 1
    · exact .inr trivial
    · exact .inl (by simp [needed,trivial,call_length hit a hi])
  have positive (a i) (hi : i < columns (radix n) l) : 0 < P a i := by
    refine lt_of_lt_of_le ?_ (spec a i hi).1
    obtain ⟨x,y⟩ := SingleRun.positive n l a i
    unfold SingleRun.out PackedRestriction.plus
    omega
  exact ⟨P,table R.1 P _ positive (fun a i hi => (spec a i hi).2.2),
    (fun a i hi => (spec a i hi).1), (fun a i hi => (spec a i hi).2.1)⟩

def rootTransform (R : Reserved n H (lengthAt n gs) p m w) :
    Transform (K R.1) (reservation n (2^n)) := by
  have spec := cap_order R (t:=2^n) (.inl (by simp [needed]))
  have hw := lt_of_lt_of_le (Nat.two_pow_pos _) spec.1
  exact ⟨_,spec.2.1,_,_,principal_product R.1 hw spec.2.2,
    Fourier.unit_divisor spec.2.2 _ (unit R.1)⟩

structure Prepared (n d M : ℕ) (a : Three n d M) (ts : List Ticket)
    (F G : Shapes (2*d)) where
  hn : 513 ≤ n
  hm : M^2 ≤ n
  hd : n*r n*ell n ≤ d
  hu : d ≤ n^5
  path : Chain (2*d) n ts F G
  agrees : trace ts = a.lists
  large : ∀ i, (F i).need ≤ 2^n
  live : PackedFourier.live G

namespace Prepared
variable (b : Prepared n d M a ts F G) {w : needed n a.lists → ℕ}
  (R : Reserved n H (lengthAt n a.lists) p m w) (A : ℕ) (V : Dots)
  (copies : I ≤ SingleRun.run n A a.lists)
  (rows : x ≤ roll n V ts 1) (cols : y ≤ roll n V ts 2) (inner : k ≤ roll n V ts 0)

def rank (reader : PackedBranch.Group.Reader (K R.1) := PackedBranch.Group.direct _) :
    Rank (OuterBlocks.simultaneous (K R.1) I x y k) :=
  b.path.formula (by have := b.hn; omega)
    (fun _ h => (a.each (by have := b.hn; omega) b.hm b.hd b.hu (b.agrees ▸ h)).1)
    (fun l h => padded_group R l (b.agrees ▸ h))
    A V (fun _ => rootTransform R)
    (fun i => (b.large i).trans (cap_order R (.inl (by simp [needed]))).1)
    (b.agrees.symm ▸ copies) rows cols inner b.live reader

theorem rank_terms (reader : PackedBranch.Group.Reader (K R.1) := PackedBranch.Group.direct _) :
    (b.rank R A V copies rows cols inner reader).terms =
      A * V 2 * V 0 * V 1 * reservation n (2^n)^(2*d) :=
  initial_terms (config A V F) (fun _ => rootTransform R)
    (fun i => (b.large i).trans (cap_order R (.inl (by simp [needed]))).1)


open GroupedCopies (Target)
open Transpose (basis)

/-- Each leg is checked separately on coordinate vectors. Combining
the three equalities needs no further statement about any history,
rank or convolution. -/
theorem valid {J S U W : Type} [DecidableEq U] [DecidableEq W] {P Q B : ℕ}
    (layout : WindowPower.Unpadded.Layout J S)
    (X : StepList R.1 S P) (Y : StepList R.1 U Q) (Z : StepList R.1 W B)
    (key : J → Option (Input I x y)) (loadY : Input I y k → U) (loadZ : Input I x k → W)
    (ports : Fin (b.rank R A V copies rows cols inner).terms → S × U × W)
    (leftOk : ∀ i w,
      Layer.run (raw X) ((extension R.1).h.map ∘ PowerDigits.start layout key i) (ports w).1 =
        (b.rank R A V copies rows cols inner).formula.maps.left i
          ((b.rank R A V copies rows cols inner).wires.get w))
    (rightOk : ∀ j w,
      Layer.run (raw Y) ((extension R.1).h.map ∘ basis (loadY j)) (ports w).2.1 =
        (b.rank R A V copies rows cols inner).formula.maps.right j
          ((b.rank R A V copies rows cols inner).wires.get w))
    (outOk : ∀ o w,
      Layer.run (raw Z) ((extension R.1).h.map ∘ basis (loadZ o)) (ports w).2.2 =
        (b.rank R A V copies rows cols inner).formula.maps.out o
          ((b.rank R A V copies rows cols inner).wires.get w))
    (i : Input I x y) (j : Input I y k) (o : Input I x k) :
    contraction ((List.finRange (b.rank R A V copies rows cols inner).terms).map ports)
      (Layer.run (raw X) ((extension R.1).h.map ∘ PowerDigits.start layout key i))
      (Layer.run (raw Y) ((extension R.1).h.map ∘ basis (loadY j)))
      (Layer.run (raw Z) ((extension R.1).h.map ∘ basis (loadZ o))) =
        (extension R.1).h.map ((tower m).D.embed ((Target I x y k).coeff i j o)) :=
  PackedFourier.contract (hom R.1) (b.rank R A V copies rows cols inner) ports i j o
    _ _ _ (leftOk i) (rightOk j) (outOk o)

include b copies rows cols inner in
/-- The same output shape and the same product count for all prime
choices, with the Bézout coefficients available after the clearing
exponents have been chosen. -/
theorem simultaneous :
    ∃ (m : choices n → ℕ) (w : choices n → needed n a.lists → ℕ),
      (∀ p, Reserved n (2^maxBits n) (lengthAt n a.lists) p.val (m p) (w p)) ∧
      (∀ p, m p ≤ 2^commonBits n) ∧
      (∀ p, let f := charge (paddedAt (w p))
            ((transforms n a.lists).map f).sum + 2*d*(f (2^n)+f (2^(n+1))) ≤ 11620*(n*d)) ∧
      (∀ p, ∃ hm : 0 < m p,
        ∃ T : Rank (OuterBlocks.simultaneous (K hm) I x y k),
          T.terms = A * V 2 * V 0 * V 1 * reservation n (2^n)^(2*d)) ∧
      ∀ (e : choices n → ℕ) (E : ℕ), (∀ j, e j ≤ E) →
        ∃ c : choices n → ℤ, (∑ j, ((m j ^ e j : ℕ):ℤ)*c j = 1) ∧
          ∀ j, (c j).natAbs ≤ 2^(28*ell n + 2*(commonBits n * E)) := by
  obtain ⟨m,w,spec,size,num,coeff⟩ := three_run_orders a b.hn b.hm b.hd b.hu
  exact ⟨m,w,spec,size,num,fun p =>
    ⟨(spec p).1,_,b.rank_terms (spec p) A V copies rows cols inner⟩,coeff⟩

end Prepared
end
end ThinMatmul.IntegralAlgebra
