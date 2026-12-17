import ThinMatmul.InterpolateRestriction

/-!
# Choosing an order of factors for each word

A permutation taking a prototype to one of its rearrangements lifts
to an actual permutation of positions, even with repeated labels.
This identifies the diagonal tensors in the same coordinate order.
-/

namespace ThinMatmul.Interpolate
open Lean.Grind ThinMatmul.Panel
universe u v
variable {I J : Type} {s d m : Nat} {K : Type u} [CommRing K]

theorem lift_perm (f : I → J) {l r : List J} (perm : l.Perm r) :
    ∀ z : List I, z.map f = l → ∃ y : List I, y.Perm z ∧ y.map f = r := by
  induction perm with
  | nil => exact fun z e => ⟨z,List.Perm.refl _,e⟩
  | cons a _ ih =>
    intro z e
    cases z with
    | nil => simp at e
    | cons x z =>
      obtain ⟨head,tail⟩ := List.cons.inj e
      obtain ⟨y,p,h⟩ := ih z tail
      exact ⟨x::y,p.cons _,by simp [head,h]⟩
  | swap a b l =>
    intro z e
    match z with
    | [] | [_] => simp at e
    | x::y::z =>
      obtain ⟨hx,hy,hz⟩ := List.cons.inj e |>.imp_right List.cons.inj
      exact ⟨y::x::z,List.Perm.swap _ _ _, by simp [hx,hy,hz]⟩
  | trans _ _ ih ik =>
    intro z e
    obtain ⟨y,p,hy⟩ := ih z e
    obtain ⟨x,q,hx⟩ := ik y hy
    exact ⟨x,q.trans p,hx⟩

theorem asList {I : Type v} (x : Fin s → I) : (List.finRange s).map x = List.ofFn x := by
  apply List.ext_getElem <;> simp

def Reorders (π : Fin s → Fin s) := ((List.finRange s).map π).Perm (List.finRange s)

theorem reorder (w v : Labels s) (p : (List.ofFn v).Perm (List.ofFn w)) :
    ∃ π : Fin s → Fin s, Reorders π ∧ v = w ∘ π := by
  obtain ⟨l,e,f⟩ := lift_perm w p.symm (List.finRange s) (asList w)
  have len : l.length = s := e.length_eq.trans List.length_finRange
  let π := fun i : Fin s => l[i.val]'(by omega)
  have h : (List.finRange s).map π = l := by
    apply List.ext_getElem <;> simp [π,len]
  refine ⟨π,by unfold Reorders; rw [h]; exact e, ofFn_inj ?_⟩
  rw [← asList (w ∘ π),← List.map_map,h,f]

theorem prod_reorder (π : Fin s → Fin s) (p : Reorders π) (x : Fin s → K) :
    prod (x ∘ π) = prod x := by
  have eq : ∀ l r : List K, l.Perm r → l.prod = r.prod := by
    intro l r e
    induction e with
    | nil => rfl
    | cons i _ ih => simp [ih]
    | swap i j l => simp only [List.prod_cons]; grind
    | trans _ _ ih ik => exact ih.trans ik
  unfold prod
  rw [← asList,← asList x,← List.map_map]
  exact eq _ _ (p.map x)

structure Selection (w : Labels s) (d m : Nat) where
  code : Digits d m → Labels s
  inj : Function.Injective code
  order : Digits d m → Fin s → Fin s
  perm : ∀ h, Reorders (order h)
  labels : ∀ h, code h = w ∘ order h

theorem select (w : Labels s) (room : m^d ≤ (typeWords w).length) :
    Nonempty (Selection w d m) := by
  obtain ⟨code,inj,typed⟩ := select_words w room
  have e := fun h => reorder w (code h) (typed h)
  exact ⟨code,inj,fun h => Classical.choose (e h),fun h => (Classical.choose_spec (e h)).1,
    fun h => (Classical.choose_spec (e h)).2⟩

theorem Selection.typed {w : Labels s} (S : Selection w d m) (h : Digits d m) :
    (List.ofFn (S.code h)).Perm (List.ofFn w) := by
  rw [S.labels,← asList,← asList w,← List.map_map]
  exact (S.perm h).map w

end ThinMatmul.Interpolate
