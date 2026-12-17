import WindowWire

set_option autoImplicit false
set_option cleanup.letToHave false
set_option maxHeartbeats 700000
namespace ThinMatmul.IntegralAlgebra.Recover
open VectorBranch
open MultiTensor (delta)
open PackedDigit (cross)
open Panel (total)
attribute [local instance high] wired
variable {m P B d : ℕ} {hm : 0 < m} {R X U : Type} {xs : List X} {us : List U}
    {Y Z : R → Type} {ys : ∀ i, List (Y i)} {zs : ∀ i, List (Z i)}
    {F : ∀ i, Y i → X → K hm} {held : Prop}

abbrev Spread (P B d : ℕ) (held : Prop) (xs : List X) {Y : R → Type}
    (ys : ∀ i, List (Y i)) (F : ∀ i, Y i → X → K hm) :=
  ∀ (I : Type) (_i : I) (h : I → R), Function.Injective h → (held → Subsingleton I) →
    SeqCode P B d (fun (y : Σ i, On (ys (h i))) (x : On xs) => F (h y.1) y.2.val x.val)

namespace Spread

@[macro_inline] def all (c : SeqCode P B d (fun (y : Σ i, On (ys i)) (x : On xs) =>
    F y.1 y.2.val x.val)) : Spread P B d held xs ys F := by
  intro I _ h inj _
  refine c.input (fun y => ⟨h y.1,y.2⟩) ?_ (fun _ _ => rfl)
  rintro ⟨i,x⟩ ⟨j,y⟩ e
  obtain rfl : i = j := inj (congrArg Sigma.fst e)
  exact congrArg (Sigma.mk i) (eq_of_heq (Sigma.mk.inj e).2)

@[macro_inline] def prepend [DecidableEq U] (c : Spread P B d held xs ys F)
    {G : X → U → K hm} (r : Wire us xs G) (nd : xs.Nodup) :
    Spread P B d held us ys (fun i y u => total xs (fun x => F i y x * G x u)) := by
  intro I w h inj one
  exact (c I w h inj one).prepend (F:=fun y : Σ i, On (ys (h i)) => F (h y.1) y.2.val) r nd

@[macro_inline] def post (c : Spread P B d held xs ys F) {G : ∀ i, Z i → Y i → K hm}
    (r : ∀ i, Wire (ys i) (zs i) (G i)) (nd : ∀ i, (ys i).Nodup) :
    Spread P B d held xs zs (fun i z x => total (ys i) (fun y => G i z y * F i y x)) := by
  intro I w h inj one
  let k := fun z : Σ i, On (zs (h i)) => (⟨z.1,(r _).1 z.2⟩ : Σ i, On (ys (h i)))
  refine (c I w h inj one).input k ?_ ?_
  · rintro ⟨i,x⟩ ⟨l,y⟩ e
    obtain rfl : i = l := congrArg Sigma.fst e
    exact congrArg (Sigma.mk i) ((r _).2.1 (eq_of_heq (Sigma.mk.inj e).2))
  · rintro ⟨i,z⟩ x
    classical
    refine Eq.trans (MultiTensor.pick _ (nd (h i)) _ ((r _).1 z).property
      (fun y => F (h i) y x.val)).symm ?_
    exact Panel.total_congr _ fun y _ => congrArg (· * _) ((r _).2.2 z y).symm

@[macro_inline] def keep (c : Spread P B d held xs ys F) [DecidableEq U] (us : List U) :
    Spread P B d held (cross xs us) (fun i => cross (ys i) us)
      (fun i y x => F i y.1 x.1 * delta y.2 x.2) := by
  intro I w h inj one
  let j : (Σ i, On (cross (ys (h i)) us)) → (Σ i, On (ys (h i))) × On us :=
    fun y => (⟨y.1,(split y.2).1⟩,(split y.2).2)
  have ji : Function.Injective j := by
    rintro ⟨i,x⟩ ⟨k,y⟩ e
    obtain rfl : i = k := congrArg (fun z => z.1.1) e
    exact congrArg (Sigma.mk i) (split.injective (Prod.ext
      (eq_of_heq (Sigma.mk.inj (congrArg Prod.fst e)).2) (show (split x).2 = (split y).2 from by have e₂ := congrArg Prod.snd e; exact e₂)))
  refine ((c I w h inj one).keep.input j ji (G:=fun y x =>
    F (h y.1) y.2.val.1 x.1.val * delta y.2.val.2 x.2.val) ?_).output
    split.symm (fun _ _ => rfl)
  intro y x
  apply congrArg (_ * ·)
  change @delta (On us) (K hm) _ (fun i j => Classical.propDecidable (i=j)) (split y.2).2 x.2 = _
  rw [same_delta (d:=inferInstance)]
  simp [delta,Subtype.ext_iff,VectorBranch.split]


end Spread
end ThinMatmul.IntegralAlgebra.Recover
