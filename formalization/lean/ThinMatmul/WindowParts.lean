import ThinMatmul.WindowRows

/-!
# Partitioning a reader window

X records the fixed data, including every digit. Each label has its
own finite set of working coordinates. A diagonal map may do arbitrary
invertible work within a part. A correction can read specified other
parts. Its list of neighbours need not be symmetric.
-/
namespace ThinMatmul.Window
open Lean.Grind ThinMatmul.Layer ThinMatmul.SpareCopies
universe u
variable {X : Type} {I : X → Type} {K : Type u} [CommRing K] {P Q : Nat}

abbrev Diagonal (K : Type u) [CommRing K] {X : Type} (I : X → Type) :=
  ∀ x, Iso K (I x)

def part (v : Vec K (Sigma I)) (x : X) : Vec K (I x) := fun i => v ⟨x,i⟩

def onParts (D : Diagonal K I) : Iso K (Sigma I) where
  f v z := (D z.1).f (part v z.1) z.2
  g v z := (D z.1).g (part v z.1) z.2
  lf := ⟨fun a b => funext fun z => congrFun ((D z.1).lf.add (part a z.1) (part b z.1)) z.2,
    fun c a => funext fun z => congrFun ((D z.1).lf.mul c (part a z.1)) z.2⟩
  lg := ⟨fun a b => funext fun z => congrFun ((D z.1).lg.add (part a z.1) (part b z.1)) z.2,
    fun c a => funext fun z => congrFun ((D z.1).lg.mul c (part a z.1)) z.2⟩
  fg v := funext fun z => congrFun ((D z.1).fg (part v z.1)) z.2
  gf v := funext fun z => congrFun ((D z.1).gf (part v z.1)) z.2

def unit (K : Type u) [CommRing K] {X : Type} (I : X → Type) : Diagonal K I :=
  fun _ => ⟨id,id,⟨fun _ _ => rfl,fun _ _ => rfl⟩,⟨fun _ _ => rfl,fun _ _ => rfl⟩,
    fun _ => rfl,fun _ => rfl⟩

def after (F D : Diagonal K I) : Diagonal K I := fun x =>
  ⟨(F x).f ∘ (D x).f, (D x).g ∘ (F x).g, (F x).lf.comp (D x).lf,
   (D x).lg.comp (F x).lg, fun v => by simp only [Function.comp_apply,(D x).fg,(F x).fg],
   fun v => by simp only [Function.comp_apply,(F x).gf,(D x).gf]⟩

theorem after_f (F D : Diagonal K I) (v : Vec K (Sigma I)) :
    (onParts (after F D)).f v = (onParts F).f ((onParts D).f v) := rfl

structure Parts {X : Type} (I : X → Type) (P : Nat) where
  rows : ∀ x, Schedule (I x)
  small : ∀ x, (rows x).size ≤ P

namespace Parts
variable (p : Parts I P)

def slots (l : List X) : List (Sigma I) :=
  l.flatMap fun x => (p.rows x).entries.map (Sigma.mk x)

theorem mem (l : List X) (s : Sigma I) : s ∈ p.slots l ↔ s.1 ∈ l := by
  constructor
  · intro h
    obtain ⟨x,hx,hy⟩ := List.mem_flatMap.mp h
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hy
    exact hx
  · intro h
    exact List.mem_flatMap.mpr ⟨s.1,h,List.mem_map.mpr ⟨s.2,(p.rows s.1).covers s.2,rfl⟩⟩

theorem size (l : List X) : (p.slots l).length ≤ l.length * P := by
  induction l with
  | nil => simp [slots]
  | cons x l ih =>
    simp only [slots,List.flatMap_cons,List.length_append,List.length_map,List.length_cons,
      Nat.succ_mul] at *
    have b : (p.rows x).entries.length ≤ P := p.small x
    omega

def schedule (s : Schedule X) : Schedule (Sigma I) :=
  ⟨p.slots s.entries,fun a => (p.mem s.entries a).mpr (s.covers a.1)⟩

end Parts

def Depends (f : Op K (Sigma I)) (l : X → List X) : Prop :=
  ∀ (v w : Vec K (Sigma I)) x, (∀ y ∈ l x, part v y = part w y) →
    part (f v) x = part (f w) x

/-- Changing the basis before and after a map cannot introduce a new
neighbour. No factor depending on the number of past steps occurs. -/
theorem local_change (F G : Diagonal K I) {f : Op K (Sigma I)}
    {l : X → List X} (h : Depends f l) :
    Depends ((onParts F).f ∘ f ∘ (onParts G).g) l := by
  intro v w x agree
  have h' := h ((onParts G).g v) ((onParts G).g w) x
    (fun y hy => congrArg (G y).g (agree y hy))
  exact congrArg (F x).f h'

omit [CommRing K] in
theorem restrict (p : Parts I P) {f : Op K (Sigma I)}
    {l : X → List X} (h : Depends f l) (s : Sigma I) :
    Local f s (p.slots (l s.1)) := by
  intro x y b
  exact congrFun (h x y s.1 fun z hz => funext fun i =>
    b ⟨z,i⟩ ((p.mem _ _).mpr hz)) s.2

structure Move (K : Type u) [CommRing K] {X : Type} (I : X → Type) (Q : Nat) where
  diag : Diagonal K I
  spill : Op K (Sigma I)
  linear : Linear spill
  near : X → List X
  short : ∀ x, (near x).length ≤ Q
  reads : Depends spill near

end ThinMatmul.Window
