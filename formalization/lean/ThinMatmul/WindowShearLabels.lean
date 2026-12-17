import ThinMatmul.WindowShearBlocks

/-!
# Preservation of the split digits

Each default edge and each charged predecessor keeps the whole tuple
of labels. The statement concerns the actual scheduled rows, so it
does not rely on cancellations in the final tensor product.
-/
namespace ThinMatmul.WindowShear
open Lean.Grind ThinMatmul.SpareCopies
open ThinMatmul.Layer (Bias Full Step Program Wire)
universe u v w w'
variable {K : Type u} [CommRing K] {A : Type v} [CommRing A] [LE A] {P : Nat}

def Labels : List (Root K P) → Type
  | [] => Unit
  | a::l => a.X × Labels l

def observe (h : Nat) : (l : List (Root K P)) → Cells h l → Labels l
  | [], _ => ()
  | _::l, z => (z.1.2.1, observe h l z.2)

section Fixed
variable {S T U V : Type}

def Fixed {U : Type w} (label : S → U) (f : Step K S P) : Prop :=
  ∀ z, label (f z).main.1 = label z ∧ ∀ e ∈ (f z).extra, label e.1 = label z

omit [CommRing K] in
theorem Fixed.map {U : Type w} {V : Type w'} {label : S → U} {f : Step K S P} (fix : Fixed label f) (g : U → V) :
    Fixed (g ∘ label) f :=
  fun z => ⟨congrArg g (fix z).1,fun e he => congrArg g ((fix z).2 e he)⟩

def productLabel (s : S → U) (t : T → V) (z : S × T) := (s z.1,t z.2)

omit [CommRing K] in
theorem inner_fixed (s : S → U) (t : T → V) {f : Step K T P} (fix : Fixed t f) :
    Fixed (productLabel s t) (Full.inner f) := by
  intro z
  constructor
  · exact congrArg (fun x => (s z.1,x)) (fix z.2).1
  · intro e he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    exact congrArg (fun x => (s z.1,x)) ((fix z.2).2 i hi)

omit [CommRing K] in
theorem outer_fixed (s : S → U) (t : T → V) {f : Step K S P} (fix : Fixed s f) :
    Fixed (productLabel s t) (Full.outer f) := by
  intro z
  constructor
  · exact congrArg (fun x => (x,t z.2)) (fix z.1).1
  · intro e he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    exact congrArg (fun x => (x,t z.2)) ((fix z.1).2 i hi)

def WireFixed (s : S → U) (t : T → U) (w : Wire K S T) : Prop :=
  ∀ z e, w z = some e → s e.1 = t z

theorem WireFixed.product {S' T' : Type} {s : S → U} {t : T → U}
    {s' : S' → V} {t' : T' → V} {w : Wire K S T} {w' : Wire K S' T'}
    (hw : WireFixed s t w) (hw' : WireFixed s' t' w') :
    WireFixed (productLabel s s') (productLabel t t') (Wire.product w w') := by
  intro z e he
  cases hv : w z.1 <;> cases hv' : w' z.2 <;> simp [Wire.product,hv,hv'] at he
  subst e
  exact Prod.ext (hw _ _ hv) (hw' _ _ hv')

theorem WireFixed.block (bias : Bias A) {s : S → U} {w : Wire K S S} (hw : WireFixed s s w)
    (f : Step K S P) (hf : f ∈ (Wire.block bias w).steps) : Fixed s f := by
  change f ∈ [fun z => Layer.Row.single ((w z).getD (z,0)).1 ((w z).getD (z,0)).2] at hf
  obtain rfl := List.mem_singleton.mp hf
  intro z
  refine ⟨?_,fun e h => False.elim (List.not_mem_nil h)⟩
  change s ((w z).getD (z,0)).1 = _
  cases hz : w z with
  | none => rfl
  | some e => exact hw z e hz

end Fixed

variable (bias : Bias A) (h : Nat) (l : List (Root K P))

theorem shear_fixed (p : Nat) (r : K) (dir : Bool)
    (f : Step K (Cells (h+1) l) P) (hf : f ∈ (shear bias h p r dir l).steps) :
    Fixed (observe (h+1) l) f := by
  induction l with
  | nil => cases hf
  | cons a l ih =>
    let s : Slots h a.factor.idx → a.X := fun z => z.2.1
    change f ∈ (shear bias h p r dir l).steps.map
      (Full.inner (S := Slots h a.factor.idx)) ++ [Full.outer (a.axis h p r dir).step] at hf
    rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
      exact inner_fixed s (observe (h+1) l) (ih g hg)
    · obtain rfl := List.mem_singleton.mp hf
      apply outer_fixed s (observe (h+1) l)
      exact fun z => ⟨congrArg s ((a.axis h p r dir).main z),a.same_label h p r dir z⟩

theorem tensor_fixed {k : Nat} (w : Wire.Family K h k)
    (hw : ∀ a : Root K P, ∀ z e, w a.factor z = some e → e.1.2.1 = z.2.1) :
    WireFixed (observe h l) (observe k l) (Wire.tensor w (factors l)) := by
  induction l with
  | nil => exact fun _ _ _ => rfl
  | cons a l ih =>
    have head : WireFixed (fun z : Fin h × a.factor.idx => z.2.1)
        (fun z : Fin k × a.factor.idx => z.2.1) (w a.factor) := hw a
    exact head.product ih

theorem pads_fixed :
    WireFixed (observe h l) (observe (h+1) l) (Wire.pads h (factors l)) := by
  apply tensor_fixed
  intro a z e he
  unfold Wire.widen at he
  split at he
  · obtain rfl := Option.some.inj he
    rfl
  · contradiction

theorem crop_fixed :
    WireFixed (observe (h+1) l) (observe h l) (Wire.crop h (factors l)) := by
  apply tensor_fixed
  intro a z e he
  obtain rfl := Option.some.inj he
  rfl

theorem swaps_fixed (p : Nat) :
    WireFixed (observe (h+1) l) (observe (h+1) l) (Wire.swaps h p (factors l)) := by
  apply tensor_fixed
  intro a z e he
  obtain rfl := Option.some.inj he
  rfl

theorem blocks_fixed (f : Step K (Cells (h+1) l) P)
    (hf : f ∈ Program.steps (blocks bias h l)) : Fixed (observe (h+1) l) f := by
  obtain ⟨m,hm,hf⟩ := List.mem_flatMap.mp hf
  have one (p : Nat) (hm : m ∈ matchingBlocks bias h l p) : Fixed (observe (h+1) l) f := by
    simp only [matchingBlocks,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with e | e | e | e <;> subst m
    · exact (swaps_fixed h l p).block bias f hf
    · exact shear_fixed bias h l p 1 true f hf
    · exact shear_fixed bias h l p 1 false f hf
    · exact shear_fixed bias h l p 1 true f hf
  rcases List.mem_append.mp hm with hm | hm
  · exact one 0 hm
  · exact one 1 hm

/-- The split grade can be any function of all the fixed labels.
Only one local matrix row is consulted for any output slot. -/
theorem grade_and_fan {G : Type w} (grade : Labels l → G) (f : Step K (Cells (h+1) l) P)
    (hf : f ∈ Program.steps (blocks bias h l)) :
    Fixed (grade ∘ observe (h+1) l) f ∧ ∀ z, ((f z).main :: (f z).extra).length ≤ P+1 :=
  ⟨(blocks_fixed bias h l f hf).map grade,fun z => Nat.succ_le_succ (f z).fit⟩

end ThinMatmul.WindowShear
