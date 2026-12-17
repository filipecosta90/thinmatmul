import ThinMatmul.MultiChoose
import ThinMatmul.PopulationRegular

/-! A single move specified by the multiset of the affected factors.
The definition quantifies over the other factors so that the next
batch may act on a different subfamily. The history records the
exact number of batches and the common parameter bounds. -/
namespace ThinMatmul.MultiState
open Lean.Grind ThinMatmul.Population ThinMatmul.Interpolate
universe u
variable {K : Type u} {s L n k i j : Nat}

deriving instance DecidableEq for Shape

structure Dims where
  copies : Nat
  xy : Nat
  yz : Nat
  zx : Nat

def Dims.atFactors (D : Dims) (f : Fin s → Shape) : Config s :=
  ⟨D.copies,D.xy,D.yz,D.zx,f⟩
def Dims.turn (D : Dims) : Dims := ⟨D.copies,D.yz,D.zx,D.xy⟩
def Dims.reflect (D : Dims) : Dims := ⟨D.copies,D.zx,D.yz,D.xy⟩

def Carries (K : Type u) (L n k i : Nat) (D E : Dims) (a b : List Shape) : Prop :=
  ∀ (rest : List Shape) {s : Nat} (f : Fin s → Shape), (List.ofFn f).Perm (a ++ rest) →
    ∃ g : Fin s → Shape, (List.ofFn g).Perm (b ++ rest) ∧
      ∃ run : History K (D.atFactors f) (E.atFactors g), run.Regular L n k ∧ run.count = i

namespace Carries
variable {D E F : Dims} {a b c a' b' : List Shape}

theorem refl (D : Dims) (a : List Shape) : Carries K L n k 0 D D a a :=
  fun _ _ f h => ⟨f,h,.stay _,trivial,rfl⟩

theorem trans (p : Carries K L n k i D E a b) (q : Carries K L n k j E F b c) :
    Carries K L n k (i+j) D F a c := by
  intro rest s f h
  obtain ⟨g,hg,u,hu,eu⟩ := p rest f h
  obtain ⟨x,hx,v,hv,ev⟩ := q rest g hg
  exact ⟨x,hx,.thenDo u v,⟨hu,hv⟩,by rw [History.count,eu,ev]⟩

theorem reorder (p : Carries K L n k i D E a b) (h : a'.Perm a) (j : b'.Perm b) :
    Carries K L n k i D E a' b' := by
  intro rest s f hf
  obtain ⟨g,hg,w⟩ := p rest f (hf.trans (h.append_right rest))
  exact ⟨g,hg.trans (j.symm.append_right rest),w⟩

theorem more (p : Carries K L n k i D E a b) (z : List Shape) :
    Carries K L n k i D E (a ++ z) (b ++ z) := by
  intro rest s f hf
  rw [List.append_assoc] at hf ⊢
  exact p (z ++ rest) f hf

theorem liftMap (p : Carries K L n k i D E a b) (u v : Shape → Shape) (h : ∀ x, v (u x) = x)
    (inv : ∀ x, u (v x) = x) (D' E' : Dims)
    (run : ∀ {s : Nat} (f g : Fin s → Shape),
      (∃ w : History K (D.atFactors f) (E.atFactors g), w.Regular L n k ∧ w.count = i) →
      ∃ z : History K (D'.atFactors (u ∘ f)) (E'.atFactors (u ∘ g)), z.Regular L n k ∧ z.count = i) :
    Carries K L n k i D' E' (a.map u) (b.map u) := by
  intro rest s f hf
  have h' := hf.map v
  simp only [List.map_ofFn,List.map_append,List.map_map,show v ∘ u = id from funext h,
    List.map_id] at h'
  obtain ⟨g,hg,w⟩ := p _ _ h'
  have g' := hg.map u
  simp only [List.map_ofFn,List.map_append,List.map_map,show u ∘ v = id from funext inv,
    List.map_id] at g'
  have t := run _ _ w
  rw [show u ∘ v ∘ f = f from funext fun i => inv (f i)] at t
  exact ⟨_,g',t⟩

theorem turn (p : Carries K L n k i D E a b) :
    Carries K L n k i D.turn E.turn (a.map Shape.turn) (b.map Shape.turn) := by
  have t : ∀ x : Shape, x.turn.turn.turn = x := by
    rintro ⟨_,_,_,i⟩
    cases i <;> rfl
  exact p.liftMap _ (Shape.turn ∘ Shape.turn) t t _ _ (fun _ _ ⟨w,h,e⟩ => ⟨w.turn,h,e⟩)

theorem reflect (p : Carries K L n k i D E a b) :
    Carries K L n k i D.reflect E.reflect (a.map Shape.reflect) (b.map Shape.reflect) := by
  have t : ∀ x : Shape, x.reflect.reflect = x := by
    rintro ⟨_,_,_,i⟩
    cases i <;> rfl
  exact p.liftMap _ Shape.reflect t t _ _ (fun _ _ ⟨w,h,e⟩ => ⟨w.reflect,h,e⟩)

theorem job (J : Job) (D : Dims) (a b c : Nat) (valid : J.move.Valid)
    (size : mult J.move J.early * J.move.h = b+c+a)
    (hb : 0 < b) (hc : 0 < c) (hl : J.size ≤ L) (hi : J.move.before ≤ 2^n)
    (q : Fin (2^n+outputLength n k J.reads-1) → K) (distinct : Function.Injective q) :
    Carries K L n k 1 D ⟨J.copies n k D.copies,D.xy,J.dots n k D.yz,D.zx⟩
      (List.ofFn (parent J.size a b J.move.h).active)
      (List.ofFn (child a b c J.word).active) := by
  intro rest s f h
  obtain ⟨π,e,perm⟩ := perm_positions _ _ _ h
  obtain ⟨hp,pe⟩ := Job.p_spec (J := J) valid
  have reg := regular_job (k := k) J valid size hb hc hl hi
  rw [← pe] at size
  subst f
  exact ⟨_,perm _,History.perform π rest.get hp size q distinct J.word (digit_room _ n),reg,rfl⟩

end Carries
end ThinMatmul.MultiState
