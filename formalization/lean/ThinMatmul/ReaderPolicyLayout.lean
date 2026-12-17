import ThinMatmul.ReaderPolicy
import ThinMatmul.WindowCursorOther
import ThinMatmul.ReaderResidueHistory

/-!
# Reading split classes on a list of possibly repeated roots

Batch numbers are shared across the roots. On one root the reserved
digits occur in strictly increasing batch order. A word determines
the indicated class of every reserved digit, including skipped digits.
-/
namespace ThinMatmul.ReaderPolicy
open Lean.Grind BlockVariance BlockVariance.Reader
universe u
variable {K : Type u} [CommRing K] {N : Nat}
    {l : List (Reader K N)} {a b : Reader K N}

structure Layout (l : List (Reader K N)) where
  time : {a : Reader K N} → Cursor a l → Fin a.m → Nat
  ordered : ∀ {a} (i : Cursor a l) (j k : Fin a.m), j < k → time i j < time i k

namespace Layout

def tail (w : Layout (a::l)) : Layout l :=
  ⟨fun i => w.time (.later a i),fun i => w.ordered (.later a i)⟩

def bits : {l : List (Reader K N)} → Layout l → Word l → Bits Nat
  | [],_,_,_,_ => false
  | a::_,w,q,t,0 =>
    (List.finRange a.m).any fun k => decide (w.time .here k = t) && (q.1 k).fst
  | _::_,w,q,t,r+1 => bits w.tail q.2 t r

variable (w : Layout l)

theorem iff_class (q : Word l) (t r : Nat) :
    w.bits q t r = true ↔ ∃ (a : Reader K N) (i : Cursor a l) (k : Fin a.m),
      i.index = r ∧ w.time i k = t ∧ (i.label q k).fst = true := by
  induction l generalizing r with
  | nil =>
    constructor
    · intro e; contradiction
    · rintro ⟨a,i,_⟩; cases i
  | cons a l ih =>
    cases r with
    | zero =>
      rw [bits,List.any_eq_true]
      constructor
      · rintro ⟨k,_,e⟩
        obtain ⟨ht,hc⟩ := Bool.and_eq_true _ _ |>.mp e
        exact ⟨a,.here,k,rfl,of_decide_eq_true ht,hc⟩
      · rintro ⟨b,i,k,e,ht,hc⟩
        cases i with
        | here => exact ⟨k,List.mem_finRange _,(Bool.and_eq_true _ _).mpr
            ⟨decide_eq_true ht,hc⟩⟩
        | later => contradiction
    | succ r =>
      rw [bits]
      erw [ih w.tail q.2 r]
      constructor
      · rintro ⟨b,i,k,rfl,ht,hc⟩
        exact ⟨b,.later a i,k,rfl,ht,hc⟩
      · rintro ⟨b,i,k,e,ht,hc⟩
        cases i with
        | here => contradiction
        | later _ i => exact ⟨b,i,k,Nat.succ.inj e,ht,hc⟩

theorem before_digit (i : Cursor a l) (j k : Fin a.m) (lt : w.time i j < w.time i k) :
    j < k := by
  rcases Nat.lt_trichotomy j.val k.val with h|h|h
  · exact h
  · rw [Fin.ext h] at lt; omega
  · have := w.ordered i k j h; omega

theorem bit (i : Cursor a l) (k : Fin a.m) (q : Word l) :
    w.bits q (w.time i k) i.index = (i.label q k).fst := by
  apply Bool.eq_iff_iff.mpr
  rw [w.iff_class]
  constructor
  · rintro ⟨b,j,t,e,h,c⟩
    obtain ⟨rfl,rfl⟩ := i.equal j e.symm
    change w.time j t = w.time j k at h
    have : t = k := by
      rcases Nat.lt_trichotomy t.val k.val with lt|eq|lt
      · have := w.ordered j t k lt; omega
      · exact Fin.ext eq
      · have := w.ordered j k t lt; omega
    subst t; exact c
  · exact fun e => ⟨a,i,k,rfl,rfl,e⟩

def Before (t : Nat) (q q' : Word l) : Prop :=
  ∀ {a : Reader K N} (i : Cursor a l) (k : Fin a.m), w.time i k < t →
    (i.label q k).fst = (i.label q' k).fst

variable {w} {t : Nat} {q q' : Word l}

theorem Before.bits_eq (e : w.Before t q q') (s : Nat) (hs : s < t) :
    w.bits q s = w.bits q' s := by
  funext r
  apply Bool.eq_iff_iff.mpr
  rw [w.iff_class,w.iff_class]
  constructor
  · rintro ⟨a,i,k,rfl,rfl,c⟩
    exact ⟨a,i,k,rfl,rfl,(e i k hs).symm.trans c⟩
  · rintro ⟨a,i,k,rfl,rfl,c⟩
    exact ⟨a,i,k,rfl,rfl,(e i k hs).trans c⟩

theorem Before.mono (e : w.Before t q q') {s : Nat} (le : s ≤ t) :
    w.Before s q q' := fun i k ht => e i k (Nat.lt_of_lt_of_le ht le)

theorem Before.replace (e : w.Before t q q') (i : Cursor a l) (x : a.D.Labels) :
    w.Before t (i.replace q x) (i.replace q' x) := by
  intro b j k ht
  by_cases eq : i.index = j.index
  · obtain ⟨rfl,rfl⟩ := i.equal j eq
    simp
  · rw [i.label_replace_other j eq,i.label_replace_other j eq]
    exact e j k ht

variable (w)

theorem before_replace (i : Cursor a l) (k : Fin a.m) (q : Word l) (x : a.D.Labels)
    (agree : i.Agrees k q x) : w.Before (w.time i k) (i.replace q x) q := by
  intro b j t ht
  by_cases eq : i.index = j.index
  · obtain ⟨rfl,rfl⟩ := i.equal j eq
    change w.time j t < w.time j k at ht
    rw [Cursor.label_replace,agree t (by intro e; subst t; omega)]
  · rw [i.label_replace_other j eq]

theorem before_local (i : Cursor a l) (k : Fin a.m) (q : Word l) (x y : a.D.Labels)
    (e : ReaderResidue.Earlier a.D k x y) :
    w.Before (w.time i k) (i.replace q x) (i.replace q y) := by
  intro b j t ht
  by_cases eq : i.index = j.index
  · obtain ⟨rfl,rfl⟩ := i.equal j eq
    rw [Cursor.label_replace,Cursor.label_replace,e t (w.before_digit _ t k ht)]
  · rw [i.label_replace_other j eq,i.label_replace_other j eq]

end Layout
end ThinMatmul.ReaderPolicy
