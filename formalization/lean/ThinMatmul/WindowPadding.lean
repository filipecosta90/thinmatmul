import ThinMatmul.WindowMultiProof

/-!
# A single padding at block entry

Every window returns the spare copies to zero. The next one therefore
starts with precisely its required padded input. The same statement
holds on arbitrary arrays of the t-fold tensor power.
-/
namespace ThinMatmul.WindowPower
open Lean.Grind ThinMatmul.Layer ThinMatmul.SpareCopies
universe u
variable {K : Type u} [CommRing K] {S T : Type}

def liftMap (p : Vec K S → Vec K T) : (t : Nat) → Vec K (Tuple S t) → Vec K (Tuple T t)
  | 0 => id
  | t+1 => kron p (liftMap p t)

theorem lift_linear {p : Vec K S → Vec K T} (hp : Linear p) (t : Nat) :
    Linear (liftMap p t) := by
  induction t with
  | zero => exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  | succ t ih => exact kron_linear hp ih

theorem intertwine (all : Schedule S) {f : Op K T} {g : Op K S} {p : Vec K S → Vec K T}
    (hf : Linear f) (hp : Linear p) (inj : Function.Injective p)
    (eq : ∀ x, f (p x) = p (g x)) (t : Nat) :
    power f t ∘ liftMap p t = liftMap p t ∘ power g t := by
  have hg : Linear g := by
    constructor
    · intro x y
      apply inj
      rw [← eq,hp.add,hf.add,eq,eq,hp.add]
    · intro a x
      apply inj
      rw [← eq,hp.mul,hf.mul,eq,hp.mul]
  have e : f ∘ p = p ∘ g := funext eq
  induction t with
  | zero => rfl
  | succ t ih =>
    exact (kron_comp (r:=f) (g:=liftMap p t) hp (power_linear hf t) all).trans
      ((congr (congrArg kron e) ih).trans
        (kron_comp (r:=p) (g:=power g t) hg (lift_linear hp t) all).symm)

end ThinMatmul.WindowPower

namespace ThinMatmul.SpareCopies
open Lean.Grind
universe u
variable {K : Type u} [CommRing K] (h : Nat)

theorem live_or_spare (r : Nat) (i : addresses (h+1) r) :
    (∃ j, i = widen h r j) ∨ spare h r i := by
  induction r with
  | zero => exact .inl ⟨(),rfl⟩
  | succ r ih =>
    by_cases e : i.1.val = h
    · exact .inr (.inl e)
    rcases ih i.2 with ⟨p,hp⟩ | s
    · have small := i.1.isLt
      exact .inl ⟨(⟨i.1.val,by omega⟩,p),Prod.ext rfl hp⟩
    · exact .inr (.inr s)

variable (l : List (Factor K))

def perCopy (f : Op K (coords l)) : Op K (cells h l) :=
  fun v z => f (readCopy h l (unpack h l z).1 v) (unpack h l z).2

theorem perCopy_read (f : Op K (coords l)) (v : Vec K (cells h l)) (i : addresses h (digits l)) :
    readCopy h l i (perCopy h l f v) = f (readCopy h l i v) := by
  funext z
  change perCopy h l f v (position h l i z) = _
  rw [perCopy,unpack_position]

theorem by_copies (v w : Vec K (cells h l)) (eq : ∀ j, readCopy h l j v = readCopy h l j w) :
    v = w := by
  funext z
  have e := congrFun (eq (unpack h l z).1) (unpack h l z).2
  simpa only [readCopy,Function.comp_apply,position_unpack] using e

theorem pad_injective : Function.Injective (axes (padding h) l) := by
  intro x y e
  apply by_copies
  intro j
  rw [← padding_copy l j x,e,padding_copy]

end ThinMatmul.SpareCopies
