import VectorBranchStack

/-!
# Compiling a fixed row of a history tree

Two histories may use the same row only when their ranks agree at
every batch held by this leg. At all other batches the parallel
reader circuit admits every branch. Each child uses its own circuit
for the remaining history and keeps its own order of roots.
-/
namespace ThinMatmul.IntegralAlgebra.VectorBranch
open MultiTensor (Tensor Restriction)
open PackedHistory (Batch Rank History numbers empty)
open PackedRestriction (Node Tree)
open PackedBranch (cut)
open Panel (total)
noncomputable section
variable {m P B d : ℕ} {hm : 0 < m} {w : Batch} {a : Fin 3} {l r : List Batch}

def Fixed (a : Fin 3) : {l : List Batch} → History l → History l → Prop
  | [],_,_ => True
  | w::_,x,y => (w.held = a → y.1 = x.1) ∧ Fixed a x.2 y.2

theorem fixed_of_numbers {base : ℕ} (hb : 4 ≤ base) (x y : History l)
    (e : numbers base empty x a = numbers base empty y a) : Fixed a x y := by
  induction l with
  | nil => trivial
  | cons w l ih =>
    obtain ⟨i,x⟩ := x
    obtain ⟨j,y⟩ := y
    refine ⟨?_,ih x y ?_⟩
    · intro h
      subst a
      exact PackedRestriction.signature_unique hb
        ((PackedRestriction.next_heads hb j y).symm.trans
          ((congrArg (PackedRestriction.heads base l w) e.symm).trans
            (PackedRestriction.next_heads hb i x)))
    · exact (PackedRestriction.next_tail hb i x a).symm.trans
        ((congrArg (PackedRestriction.tail base l w a) e).trans (PackedRestriction.next_tail hb j y a))

theorem fixed_cut (x y : History (l++r)) (h : Fixed a x y) :
    Fixed a (cut r l x).1 (cut r l y).1 ∧ Fixed a (cut r l x).2 (cut r l y).2 := by
  induction l with
  | nil => exact ⟨trivial,h⟩
  | cons w l ih =>
    obtain ⟨i,x⟩ := x
    obtain ⟨j,y⟩ := y
    obtain ⟨p,q⟩ := ih x y h.2
    exact ⟨⟨h.1,p⟩,q⟩

theorem cut_inj : Function.Injective (cut r l) := by
  induction l with
  | nil => exact fun _ _ h => congrArg Prod.snd h
  | cons w l ih =>
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    exact Prod.ext (congrArg (fun t => t.1.1) h)
      (ih (Prod.ext (congrArg (fun t => t.1.2) h) (by have e := congrArg Prod.snd h; exact e)))

abbrev Selected (a : Fin 3) (x : History l) := {y // Fixed a x y}

def depth (l : List Batch) := (l.map Batch.s).sum

def Reading (P B : ℕ) (a : Fin 3) {X Z : Type} (xs : List X) (zs : List Z)
    (F : History l → Z → X → K hm) :=
  ∀ x : History l, Small hm P B (depth l) (fun (z : Σ _ : Selected a x, On zs) (u : On xs) =>
    F z.1.val z.2.val u.val)

namespace Reading
variable {X Y Z U : Type} {xs : List X} {ys : List Y} {zs : List Z} {us : List U}

theorem leaf {F : Z → X → K hm} (c : Route xs zs F) :
    Reading P B a xs zs (l:=[]) (fun _ => F) := by
  intro _
  refine c.small.input (fun z => z.2) ?_ (fun _ _ => rfl)
  rintro ⟨⟨⟨⟩,_⟩,z⟩ ⟨⟨⟨⟩,_⟩,u⟩ e
  exact congrArg (Sigma.mk _) e

theorem prepend {F : History l → Z → X → K hm} {G : X → U → K hm}
    (c : Reading P B a xs zs F) (r : Route us xs G) (nd : xs.Nodup) :
    Reading P B a us zs (fun h z u => total xs (fun x => F h z x * G x u)) := by
  intro x
  have q : Fan P B (depth l) False xs (fun _ : Selected a x => zs)
      (fun i => F i.val) := Fan.all (c x)
  exact q.prepend r nd _ id Function.injective_id (fun h => h.elim)

theorem post {F : History l → Y → X → K hm} {G : History l → Z → Y → K hm}
    (c : Reading P B a xs ys F) (r : ∀ i, Route ys zs (G i)) (nd : ys.Nodup) :
    Reading P B a xs zs (fun h z x => total ys (fun y => G h z y * F h y x)) := by
  intro x
  have q : Fan P B (depth l) False xs (fun _ : Selected a x => ys)
      (fun i => F i.val) := Fan.all (c x)
  exact q.post (G:=fun i => G i.val) (zs:=fun _ => zs)
    (fun _ => r _) (fun _ => nd) _ id Function.injective_id (fun h => h.elim)

private theorem link {I : Type} {J V : I → Type} {ys : ∀ i, List (V i)}
    (F : ∀ i, V i → X → K hm) (G : ∀ i, J i → V i → K hm)
    (c : Small hm P B d (fun (y : Σ i, On (ys i)) (x : On xs) => F y.1 y.2.val x.val))
    (g : ∀ i, Small hm P B (depth r) (fun (z : J i) (y : On (ys i)) => G i z y.val))
    (nd : ∀ i, (ys i).Nodup) :
    Small hm P B (d+depth r) (fun (z : Σ i,J i) (x : On xs) =>
      total (ys z.1) (fun y => G z.1 z.2 y * F z.1 y x.val)) := by
  refine (c.join g (fun i => (ys i).attach) (fun i => (nd i).attach)
    (fun _ => List.mem_attach _)).input id Function.injective_id ?_
  exact fun z x => attached _ (fun y => G z.1 z.2 y * F z.1 y x.val)

theorem branch {V : Rank w → Type} {vs : ∀ i, List (V i)}
    {F : ∀ i, V i → X → K hm} {G : ∀ i, History l → Z → V i → K hm}
    (c : Fan P B w.s (w.held = a) xs vs F)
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
    (fun t => F t.val) (fun t z => G t.val z.1.val z.2.val)
    (c I Subtype.val Subtype.val_injective one) (fun t => g t.val h) (fun t => nd t.val)
  exact q.input k ki (fun _ _ => rfl)

theorem append {F : History l → Y → X → K hm} {G : History l → History r → Z → Y → K hm}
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
  have q := link (r:=r) (I:=I) (J:=fun _ => J) (ys:=fun _ => ys)
    (fun t => F t.val) (fun t z => G t.val z.1.val z.2.val)
    (c (cut r l x).1) (fun t => g t.val (cut r l x).2) (fun _ => nd)
  rw [show depth (l++r) = depth l + depth r by simp [depth]]
  exact q.input k ki (fun _ _ => rfl)
end Reading

end
end ThinMatmul.IntegralAlgebra.VectorBranch
