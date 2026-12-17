import RouteRanked
namespace ThinMatmul.IntegralAlgebra.VectorBranch.Routed
open MultiTensor (Tensor Restriction delta)
open PackedHistory (Batch Rank Active)
open PackedRestriction (Siblings)
open PackedBranch PackedBranch.Parallel
noncomputable section
open Classical
variable {m P B l d s I Q V U W n a b c r : ℕ} {hm : 0 < m}
  {t : Batch} {j : Job} {R : Type}

/-- A terminal address need only be defined on scheduled positions. -/
def Extract {X Y : Type} (xs : List X) (ys : List Y) (F : Y → X → K hm) :=
  ∃ j : On ys → On xs, Function.Injective j ∧
    ∀ y x, F y.val x = delta (j y).val x

theorem extract_image {X Y : Type} {xs : List X} {ys : List Y} {F : Y → X → K hm}
    (f : X → Y) (full : ∀ i, i ∈ xs) (hit : ∀ y ∈ ys, ∃ i, f i = y)
    (eq : ∀ i x, F (f i) x = delta i x) : Extract xs ys F := by
  let j (y : On ys) : On xs := ⟨(hit _ y.property).choose,full _⟩
  have back (y : On ys) : f (j y).val = y.val := (hit _ y.property).choose_spec
  refine ⟨j,fun i k e => Subtype.ext ((back i).symm.trans ((congrArg (fun a => f a.val) e).trans
    (back k))),fun y x => ?_⟩
  exact (congrArg (fun t => F t x) (back y).symm).trans (eq _ _)

theorem post_fan {X : Type} {held : Prop} {xs : List X} {Y Z : R → Type}
    {ys : ∀ i, List (Y i)} {zs : ∀ i, List (Z i)} {F : ∀ i, Y i → X → K hm}
    (c : Fan P B d held xs ys F) {G : ∀ i, Z i → Y i → K hm}
    (r : ∀ i, Extract (ys i) (zs i) (G i)) (nd : ∀ i, (ys i).Nodup) :
    Fan P B d held xs zs (fun i z x => Panel.total (ys i) (fun y => G i z y * F i y x)) := by
  intro I h inj one
  obtain ⟨v,hv⟩ := c I h inj one
  choose j ji eq using r
  let k := fun z : Σ i, On (zs (h i)) => (⟨z.1,j _ z.2⟩ : Σ i, On (ys (h i)))
  refine ⟨v.input k ?_ ?_,hv⟩
  · rintro ⟨i,x⟩ ⟨l,y⟩ e
    obtain rfl : i = l := congrArg Sigma.fst e
    exact congrArg (Sigma.mk i) (ji _ (eq_of_heq (Sigma.mk.inj e).2))
  · rintro ⟨i,z⟩ x
    refine Eq.trans (MultiTensor.pick _ (nd (h i)) _ (j _ z).property
      (fun y => F (h i) y x.val)).symm ?_
    exact Panel.total_congr _ fun y _ => congrArg (· * _) (eq _ z y).symm

def Extracts {T D : Tensor (K hm)} (f : Restriction T D) :=
  Extract T.xs D.xs f.maps.left ∧ Extract T.ys D.ys f.maps.right ∧ Extract T.zs D.zs f.maps.out

theorem post {T : Tensor (K hm)} {D E : Rank t → Tensor (K hm)}
    {f : Siblings T D} (c : Family P B d f) {g : ∀ i, Restriction (D i) (E i)}
    (r : ∀ i, Extracts (g i)) (nd : ∀ i, (D i).Distinct) : Family P B d (f.post g) :=
  ⟨post_fan c.1 (fun i => (r i).1) (fun i => (nd i).1),
    post_fan c.2.1 (fun i => (r i).2.1) (fun i => (nd i).2.1),
    post_fan c.2.2 (fun i => (r i).2.2) (fun i => (nd i).2.2)⟩

open MultiTensor (mem_pair)
open MultiState (held_mem reader_mem)
open Copies (combine)
variable {T : Tensor (K hm)} {v : ℕ} {a : MultiState.Block s}
  {g : Stack T v a.active}

theorem flattened (hg : g.closed) (I Q : ℕ) : Extracts (g.flatten I Q) := by
  have all (j : Fin I × Fin Q) : j ∈ (PackedBranch.reserve (K hm) I Q).ys :=
    mem_pair (List.mem_finRange _) (List.mem_finRange _)
  refine ⟨extract_image g.sendX (fun x => mem_pair (g.x.cover _) (List.mem_finRange _)) ?_ ?_,
    extract_image g.sendY (fun x => mem_pair (g.y.cover _) (all _)) ?_ ?_,
    extract_image g.sendZ (fun x => mem_pair (g.z.cover _) (all _)) ?_ ?_⟩
  · intro x hx
    obtain ⟨i,_,hi⟩ := g.x.onto 0 x.2 (held_mem.mp hx)
    exact ⟨(i,x.1),Prod.ext rfl hi⟩
  · intro i x
    exact (congrFun (Stack.flatten_left (I:=I) (Q:=Q) hg i) x).trans (same_delta _ _)
  · intro x hx
    obtain ⟨j,k,e⟩ := factor_index x.2.1
    obtain ⟨i,h,hi⟩ := g.y.onto k x.2.2 (reader_mem.mp hx)
    exact ⟨(i,x.1,j),Prod.ext rfl (Prod.ext ((congrArg (Copies.combine j) h).trans e) hi)⟩
  · intro i x
    exact (congrFun (Stack.flatten_right (I:=I) (Q:=Q) hg i) x).trans (same_delta _ _)
  · intro x hx
    obtain ⟨j,k,e⟩ := factor_index x.2.1
    obtain ⟨i,h,hi⟩ := g.z.onto k x.2.2 (reader_mem.mp hx)
    exact ⟨(i,x.1,j),Prod.ext rfl (Prod.ext ((congrArg (Copies.combine j) h).trans e) hi)⟩
  · intro i x
    exact (congrFun (Stack.flatten_out (I:=I) (Q:=Q) hg i) x).trans (same_delta _ _)

theorem take (hg : g.closed) (I : ℕ) (room : Q*v ≤ V) : Routing (g.take I room) := by
  have cast : Function.Injective (Stack.castDot (s:=s) (I:=I) room) := by
    intro x y hxy
    simp only [Stack.castDot,Prod.mk.injEq,PackedBranch.cast_eq] at hxy
    exact Prod.ext hxy.1 (Prod.ext hxy.2.1 hxy.2.2)
  simp only [Routing,Stack.take,MultiTensor.route]
  exact ⟨⟨g.sendX,fun x _ => held_mem.mpr (g.x.bound x.1),
      fun _ _ _ _ e => Stack.injX hg e,fun _ _ => same_delta _ _⟩,
    ⟨Stack.castDot room ∘ g.sendY,fun x _ => reader_mem.mpr (g.y.bound x.1),
      fun _ _ _ _ e => Stack.injY hg (cast e),fun _ _ => same_delta _ _⟩,
    ⟨Stack.castDot room ∘ g.sendZ,fun x _ => reader_mem.mpr (g.z.bound x.1),
      fun _ _ _ _ e => Stack.injZ hg (cast e),fun _ _ => same_delta _ _⟩⟩

end
end ThinMatmul.IntegralAlgebra.VectorBranch.Routed
