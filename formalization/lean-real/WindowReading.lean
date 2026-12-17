import WindowFamily
import WindowJoin
set_option autoImplicit false
set_option cleanup.letToHave false
set_option maxHeartbeats 910000
namespace ThinMatmul.IntegralAlgebra.Recover
open VectorBranch
open MultiTensor (Tensor Restriction)
open PackedHistory (Batch Rank History numbers empty)
open PackedRestriction (Node Tree)
open PackedBranch (cut)
open Panel (total)
attribute [local instance high] wired
variable {m P B d : ℕ} {hm : 0 < m} {w : Batch} {a : Fin 3} {l r : List Batch}


def selectedList {T : Type} (p : T → Prop) [DecidablePred p] (l : List T) : List {x // p x} :=
  l.filterMap (fun x => if h : p x then some ⟨x,h⟩ else none)

theorem selected_full {T : Type} (p : T → Prop) [DecidablePred p] (l : List T)
    (h : ∀ x, x ∈ l) (x : {x // p x}) : x ∈ selectedList p l :=
  List.mem_filterMap.mpr ⟨x.val,h _,dite_eq_left x.property⟩

def fixedDec (a : Fin 3) : {l : List Batch} → (x y : History l) → Decidable (Fixed a x y)
  | [],_,_ => isTrue trivial
  | w::_,x,y =>
    letI := fixedDec a x.2 y.2
    inferInstanceAs (Decidable ((w.held = a → y.1 = x.1) ∧ Fixed a x.2 y.2))

abbrev Reading (P B : ℕ) (a : Fin 3) {X Z : Type} (xs : List X) (zs : List Z)
    (F : History l → Z → X → K hm) :=
  ∀ x : History l, SeqCode P B (depth l) (fun (z : Σ _ : Selected a x, On zs) (u : On xs) =>
    F z.1.val z.2.val u.val)

namespace Reading
variable {X Y Z U : Type} {xs : List X} {ys : List Y} {zs : List Z} {us : List U}

@[macro_inline] def leaf {F : Z → X → K hm} (c : Wire xs zs F) :
    Reading P B a xs zs (l:=[]) (fun _ => F) := by
  intro _
  refine SeqCode.routed (fun z => c.1 z.2) ?_ ?_
  · rintro ⟨⟨⟨⟩,_⟩,z⟩ ⟨⟨⟨⟩,_⟩,u⟩ e
    exact congrArg (Sigma.mk _) (c.2.1 e)
  · intro y x
    dsimp only
    rw [c.2.2]
    by_cases e : c.1 y.2 = x
    · simp only [MultiTensor.delta,e,ite_true]
    · have ne : (c.1 y.2).val ≠ x.val := fun h => e (Subtype.ext h)
      simp only [MultiTensor.delta,e,ne,ite_false]

@[macro_inline] def prepend [DecidableEq U] {F : History l → Z → X → K hm} {G : X → U → K hm}
    (c : Reading P B a xs zs F) (r : Wire us xs G) (nd : xs.Nodup) :
    Reading P B a us zs (fun h z u => total xs (fun x => F h z x * G x u)) := by
  intro x
  exact (c x).prepend (F:=fun z : Σ _ : Selected a x, On zs => F z.1.val z.2.val) r nd

@[macro_inline] def link [DecidableEq X] {I : Type} {J V : I → Type} {ys : ∀ i, List (V i)}
    (i₀ : List I) (allI : ∀ i, i ∈ i₀) (F : ∀ i, V i → X → K hm) (G : ∀ i, J i → V i → K hm)
    (c : SeqCode P B d (fun (y : Σ i, On (ys i)) (x : On xs) => F y.1 y.2.val x.val))
    (g : ∀ i, SeqCode P B (depth r) (fun (z : J i) (y : On (ys i)) => G i z y.val))
    (nd : ∀ i, (ys i).Nodup) :
    SeqCode P B (d+depth r) (fun (z : Σ i,J i) (x : On xs) =>
      total (ys z.1) (fun y => G z.1 z.2 y * F z.1 y x.val)) := by
  refine (c.join i₀ allI g (fun i => (ys i).attach) (fun i => (nd i).attach)
    (fun _ => List.mem_attach _)).input id Function.injective_id ?_
  exact fun z x => attached _ (fun y => G z.1 z.2 y * F z.1 y x.val)

@[macro_inline] def branch [DecidableEq X] {V : Rank w → Type} {vs : ∀ i, List (V i)}
    {F : ∀ i, V i → X → K hm} {G : ∀ i, History l → Z → V i → K hm}
    (c : Spread P B w.s (w.held = a) xs vs F)
    (g : ∀ i, Reading P B a (vs i) zs (G i)) (nd : ∀ i, (vs i).Nodup) :
    Reading P B a xs zs (l:=w::l) (fun h z x =>
      total (vs h.1) (fun y => G h.1 h.2 z y * F h.1 y x)) := by
  rintro ⟨i,h⟩
  let I := {k // w.held = a → k = i}
  let J := Σ _ : Selected a h, On zs
  let k : (Σ _ : Selected a (l:=w::l) (i,h), On zs) → Σ _ : I,J :=
    fun z => ⟨⟨z.1.val.1,z.1.property.1⟩,⟨z.1.val.2,z.1.property.2⟩,z.2⟩
  have ki : Function.Injective k := by
    rintro ⟨⟨⟨i,x⟩,hx⟩,u⟩ ⟨⟨⟨j,y⟩,hy⟩,v⟩ e
    obtain rfl : i = j := congrArg (fun z => z.1.val) e
    obtain rfl : x = y := congrArg (fun z => z.2.1.val) e
    obtain rfl : u = v := congrArg (fun z => z.2.2) e
    rfl
  have one : w.held = a → Subsingleton I :=
    fun e => ⟨fun x y => Subtype.ext ((x.property e).trans (y.property e).symm)⟩
  have q := link (r:=l) (I:=I) (J:=fun _ => J) (ys:=fun t => vs t.val)
    (selectedList (fun k => w.held = a → k = i) (List.finRange _))
    (selected_full _ _ List.mem_finRange)
    (fun t => F t.val) (fun t z => G t.val z.1.val z.2.val)
    (c I ⟨i,fun _ => rfl⟩ Subtype.val Subtype.val_injective one) (fun t => g t.val h) (fun t => nd t.val)
  exact q.input k ki (fun _ _ => rfl)

@[macro_inline] def append [DecidableEq X] {F : History l → Y → X → K hm} {G : History l → History r → Z → Y → K hm}
    (c : Reading P B a xs ys F) (g : ∀ i, Reading P B a ys zs (G i)) (nd : ys.Nodup) :
    Reading P B a xs zs (l:=l++r) (fun h z x => total ys
      (fun y => G (cut r l h).1 (cut r l h).2 z y * F (cut r l h).1 y x)) := by
  intro x
  let I := Selected a (cut r l x).1
  let J := Σ _ : Selected a (cut r l x).2, On zs
  let k : (Σ _ : Selected a x, On zs) → Σ _ : I,J :=
    fun z => ⟨⟨(cut r l z.1.val).1,(fixed_cut x _ z.1.property).1⟩,
      ⟨(cut r l z.1.val).2,(fixed_cut x _ z.1.property).2⟩,z.2⟩
  have ki : Function.Injective k := by
    rintro ⟨⟨p,hp⟩,u⟩ ⟨⟨q,hq⟩,v⟩ e
    obtain rfl : p = q := cut_inj (l:=l) (r:=r) (Prod.ext
      (congrArg (fun z => z.1.val) e) (congrArg (fun z => z.2.1.val) e))
    obtain rfl : u = v := congrArg (fun z => z.2.2) e
    rfl
  letI : DecidablePred (Fixed a (cut r l x).1) := fixedDec _ _
  have q := link (r:=r) (I:=I) (J:=fun _ => J) (ys:=fun _ => ys)
    (selectedList (Fixed a (cut r l x).1) (PackedHistory.all l))
    (selected_full _ _ PackedHistory.mem_all)
    (fun t => F t.val) (fun t z => G t.val z.1.val z.2.val)
    (c (cut r l x).1) (fun t => g t.val (cut r l x).2) (fun _ => nd)
  rw [show depth (l++r) = depth l + depth r by simp [depth]]
  exact q.input k ki (fun _ _ => rfl)
end Reading

end ThinMatmul.IntegralAlgebra.Recover
