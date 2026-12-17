import ThinMatmul.Descent

/-!
A correctness identity for a list of simultaneous products can be
transported to an arbitrary field receiving the base field. There is
no assumption that the extension used to construct the list embeds
into that target field.
-/
namespace ThinMatmul.Copies
open Lean.Grind ThinMatmul.ScanCircuit ThinMatmul.Transpose ThinMatmul.Universal
open Lean.Grind.IntModule Lean.Grind.AddCommMonoid
universe u v u'
variable {K : Type u} {L : Type v} {E : Type u'} [CommRing K] [CommRing L] [CommRing E]
  {I : Type} {d b k r e : Nat}

structure Hom (K : Type u) (L : Type v) [CommRing K] [CommRing L] where
  map : K → L
  one : map 1 = 1
  add : ∀ a b, map (a+b) = map a + map b
  mul : ∀ a b, map (a*b) = map a * map b

namespace Hom
variable (f : Hom K L)
theorem zero : f.map 0 = 0 := by
  have h := f.add 0 0
  rw [add_zero] at h
  grind

theorem sum (l : List I) (x : I → K) :
    f.map (sumOn l x) = sumOn l (f.map ∘ x) := by
  induction l with
  | nil => exact f.zero
  | cons i l ih => rw [sumOn_cons, f.add, ih, sumOn_cons]; rfl

theorem lift_unit [DecidableEq I] (i j : I) (a : L) :
    unit i j • a = f.map (basis i j) * a := by
  by_cases h : j = i
  · simp [h,unit,basis,put,one_zsmul,f.one,Semiring.one_mul]
  · simp [h,unit,basis,put,zero_zsmul,f.zero,Semiring.zero_mul]

theorem transport (l : List I) (x v : I → K) (a : L) :
    pairing l (f.map ∘ x) (fun i => f.map (v i) * a) = f.map (pairing l x v) * a := by
  induction l with
  | nil => simp [pairing,f.zero,Semiring.zero_mul]
  | cons i l ih =>
    unfold pairing at *
    simp only [List.map_cons, List.sum_cons,Function.comp_apply,f.add,f.mul]
    simp only [Function.comp_apply] at ih
    rw [ih]
    grind
end Hom

theorem pair_add (l : List I) (c x y : I → K) :
    pairing l c (fun i => x i+y i) = pairing l c x + pairing l c y := by
  simp only [pairing,Semiring.left_distrib]
  exact sumOn_add l (fun i => c i*x i) (fun i => c i*y i)

namespace Formula
variable (F : Formula K d b k r e) (f : Hom K L)
def changeField : Formula L d b k r e where
  choose := F.choose
  extra i := f.map ∘ F.extra i
  right i := f.map ∘ F.right i
  output i := f.map ∘ F.output i

def answer (o : YIndex d b k) (X : XIndex d b → K) (Y : YIndex d b k → K) :=
  sumOn (List.finRange r) (fun w => F.output o w *
    (F.left X (F.choose w) * pairing (schedule d b k).entries (F.right w) Y))

def target (o : YIndex d b k) (X : XIndex d b → K) (Y : YIndex d b k → K) :=
  sumOn (List.finRange b) (fun j => X (o.1,o.2.1,j) * Y (o.1,j,o.2.2))

theorem add_left (o : YIndex d b k) (X W : XIndex d b → K) (Y : YIndex d b k → K) :
    F.answer o (fun i => X i + W i) Y = F.answer o X Y + F.answer o W Y := by
  have l (q : Row d b e) : F.left (fun i => X i+W i) q = F.left X q + F.left W q := by
    cases q with
    | inl => rfl
    | inr => exact pair_add _ _ _ _
  simp only [answer, l, Semiring.right_distrib, Semiring.left_distrib, sumOn_add]

theorem add_right (o : YIndex d b k) (X : XIndex d b → K) (Y W : YIndex d b k → K) :
    F.answer o X (fun i => Y i + W i) = F.answer o X Y + F.answer o X W := by
  simp only [answer,pair_add,Semiring.left_distrib,sumOn_add]

theorem unit_eq (o : YIndex d b k) (i : XIndex d b) (j : YIndex d b k) (x y : L) :
    (F.changeField f).answer o (fun a => unit i a • x) (fun a => unit j a • y) =
      f.map (F.answer o (basis i) (basis j)) * (x*y) := by
  have first (q : Row d b e) :
      (F.changeField f).left (fun a => unit i a • x) q = f.map (F.left (basis i) q) * x := by
    cases q with
    | inl a => exact f.lift_unit i a x
    | inr a =>
      simp only [f.lift_unit]
      exact f.transport _ _ _ _
  simp only [answer,first, f.sum, mul_out]
  apply congrArg (sumOn _)
  funext w
  simp only [f.lift_unit,changeField,f.transport,Function.comp_apply,f.mul]
  grind

theorem target_unit (f : Hom K L) (o : YIndex d b k) (i : XIndex d b) (j : YIndex d b k)
    (x y : L) : target o (fun a => unit i a • x) (fun a => unit j a • y) =
      f.map (target o (basis i) (basis j)) * (x*y) := by
  simp only [target,f.lift_unit,f.sum,mul_out]
  apply congrArg (sumOn _)
  funext w
  simp only [Function.comp_apply,f.mul]
  grind

theorem change_correct (ok : F.Correct) : (F.changeField f).Correct := by
  intro X Y c i l
  let o : YIndex d b k := (c,i,l)
  let G := F.changeField f
  refine by_coordinates (schedule d b b)
    (fun Z => G.answer o Z Y) (fun Z => target o Z Y)
    (fun U V => G.add_left o U V Y)
    (by intros; simp only [target,Semiring.right_distrib,sumOn_add]) ?_ X
  intro a x
  let Z := fun q => unit a q • x
  refine by_coordinates (schedule d b k) (G.answer o Z) (target o Z)
    (G.add_right o Z)
    (by intros; simp only [target,Semiring.left_distrib,sumOn_add]) ?_ Y
  intro j y
  unfold G Z
  rw [unit_eq, target_unit f]
  exact congrArg (fun s => f.map s * (x*y)) (ok (basis a) (basis j) c i l)


/-- Finish the earlier finite formula lemma from independent copies over a coordinate algebra.
K is the prime subfield, E the algebra used for the construction, and L
the final scalar field. The hypothesis on extra forms counts only the
stored slots, with the factor a for projection. -/
theorem finish {a H B h : Nat} (G : Formula E d b k r e)
    (D : Coordinates K E a) (f : Hom K L) (ok : G.Correct)
    (hp : 0 < H) (bp : 0 < b) (fit : H*H ≤ d)
    (side : 2 ≤ H*b) (cap : H*b ≤ B) (narrow : k ≤ H*b)
    (wide : (H*b)^(h-2) ≤ k^(2*h))
    (terms : (r*(a*a))^h ≤ (H*b*(H*b))^h*(H*b))
    (gap : 16^h*(e*a) ≤ H*b*(H*b)) :
    FiniteFormula.ExistsFormula L B h :=
  ((G.descend D).changeField f).exists_formula hp bp fit
    ((G.descend D).change_correct f (G.descend_correct D ok)) side cap narrow wide terms gap

end Formula
end ThinMatmul.Copies
