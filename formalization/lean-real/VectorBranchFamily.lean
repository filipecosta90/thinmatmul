import VectorBranchFork

/-!
# Parallel reading with a fixed held rank

On a reader leg we admit every selected subset of ranks. On a held
leg at most one rank is selected. The invariant survives injections,
permutations and multiplication by the untouched coordinates.
-/
namespace ThinMatmul.IntegralAlgebra.VectorBranch
open MultiTensor (delta Tensor Restriction)
open PackedHistory (Batch Rank)
open PackedRestriction (Siblings)
open Panel (total)
open PackedDigit (cross)
noncomputable section
open Classical
variable {m P B d : ℕ} {hm : 0 < m} {X Y Z U R : Type}

/-- A restricted coordinate injection acts as a column of the identity. -/
def Route (xs : List X) (ys : List Y) (F : Y → X → K hm) :=
  ∃ j : Y → X, (∀ y ∈ ys, j y ∈ xs) ∧
    (∀ u ∈ ys, ∀ v ∈ ys, j u = j v → u = v) ∧ ∀ y x, F y x = delta (j y) x

namespace Route
variable {xs : List X} {ys : List Y} {F : Y → X → K hm}

theorem of_map [DecidableEq X] (j : Y → X)
    (ok : ∀ y ∈ ys, j y ∈ xs) (inj : ∀ u ∈ ys, ∀ v ∈ ys, j u = j v → u = v) :
    Route xs ys (fun y x => (delta (j y) x : K hm)) :=
  ⟨j,ok,inj,fun _ _ => same_delta _ _⟩

theorem of_inj [DecidableEq X] (j : Y → X)
    (ok : ∀ y ∈ ys, j y ∈ xs) (inj : Function.Injective j) :
    Route xs ys (fun y x => (delta (j y) x : K hm)) :=
  of_map j ok (fun _ _ _ _ e => inj e)

theorem small (h : Route xs ys F) :
    Small hm P B 0 (fun (y : On ys) (x : On xs) => F y.val x.val) := by
  obtain ⟨j,ok,inj,e⟩ := h
  exact ⟨(Program.route hm P B j ok inj).eq (fun y x => (e _ _).symm),le_rfl⟩
end Route

def Routing {T D : Tensor (K hm)} (f : Restriction T D) :=
  Route T.xs D.xs f.maps.left ∧ Route T.ys D.ys f.maps.right ∧ Route T.zs D.zs f.maps.out

def Fan (P B d : ℕ) (held : Prop) (xs : List X) {Y : R → Type}
    (ys : ∀ i, List (Y i)) (F : ∀ i, Y i → X → K hm) : Prop :=
  ∀ (I : Type) (h : I → R), Function.Injective h → (held → Subsingleton I) →
    Small hm P B d (fun (y : Σ i, On (ys (h i))) (x : On xs) => F (h y.1) y.2.val x.val)

namespace Fan
variable {held : Prop} {xs : List X} {Y Z : R → Type} {ys : ∀ i, List (Y i)}
    {zs : ∀ i, List (Z i)} {F : ∀ i, Y i → X → K hm}

theorem all (c : Small hm P B d (fun (y : Σ i, On (ys i)) (x : On xs) =>
    F y.1 y.2.val x.val)) : Fan P B d held xs ys F := by
  intro I h inj _
  obtain ⟨c,le⟩ := c
  refine ⟨c.input (fun y => ⟨h y.1,y.2⟩) ?_ (fun _ _ => rfl),le⟩
  rintro ⟨i,x⟩ ⟨j,y⟩ e
  obtain rfl : i = j := inj (congrArg Sigma.fst e)
  exact congrArg (Sigma.mk i) (eq_of_heq (Sigma.mk.inj e).2)

theorem unique [DecidableEq X] :
    Fan P B d True xs (fun _ : R => xs) (fun _ => (delta (K:=K hm))) := by
  intro I h _ singleton
  let j := fun y : Σ _ : I, On xs => y.2
  have inj : Function.Injective j := by
    rintro ⟨i,x⟩ ⟨k,y⟩ e
    obtain rfl := (singleton trivial).elim i k
    exact congrArg (Sigma.mk i) e
  exact ⟨(Circuit.route hm P B j inj).eq (by
    intro y x; simp [j,delta,Subtype.ext_iff]),Nat.zero_le _⟩

theorem prepend (c : Fan P B d held xs ys F) {us : List U} {G : X → U → K hm}
    (r : Route us xs G) (nd : xs.Nodup) :
    Fan P B d held us ys (fun i y u => total xs (fun x => F i y x * G x u)) := by
  intro I h inj one
  obtain ⟨v,hv⟩ := c I h inj one
  obtain ⟨g,hg⟩ := r.small (P:=P) (B:=B)
  refine ⟨(g.after v xs.attach nd.attach (List.mem_attach _)).eq
    (fun y u => attached xs (fun x => F (h y.1) y.2.val x * G x u.val)),?_⟩
  simp only [Circuit.eq,Circuit.after,List.length_append,List.length_map]
  omega

theorem post (c : Fan P B d held xs ys F) {G : ∀ i, Z i → Y i → K hm}
    (r : ∀ i, Route (ys i) (zs i) (G i)) (nd : ∀ i, (ys i).Nodup) :
    Fan P B d held xs zs (fun i z x => total (ys i) (fun y => G i z y * F i y x)) := by
  intro I h inj one
  obtain ⟨v,hv⟩ := c I h inj one
  choose j ok ji eq using r
  let k := fun z : Σ i, On (zs (h i)) => (⟨z.1,j _ z.2.val,ok _ _ z.2.property⟩ : Σ i, On (ys (h i)))
  refine ⟨v.input k ?_ ?_,hv⟩
  · rintro ⟨i,x⟩ ⟨l,y⟩ e
    obtain rfl : i = l := congrArg Sigma.fst e
    exact congrArg (Sigma.mk i) (Subtype.ext (ji _ _ x.property _ y.property
      (congrArg Subtype.val (eq_of_heq (Sigma.mk.inj e).2))))
  · rintro ⟨i,z⟩ x
    refine Eq.trans (MultiTensor.pick _ (nd (h i)) _ (ok _ _ z.property)
      (fun y => F (h i) y x.val)).symm ?_
    exact Panel.total_congr _ fun y _ => congrArg (· * _) (eq _ _ y).symm

theorem keep (c : Fan P B d held xs ys F) [DecidableEq U] (us : List U) :
    Fan P B d held (cross xs us) (fun i => cross (ys i) us)
      (fun i y x => F i y.1 x.1 * delta y.2 x.2) := by
  intro I h inj one
  obtain ⟨v,hv⟩ := c I h inj one
  let g := Program.route hm P B (xs:=us) (ys:=us) id (fun _ h => h) (fun _ _ _ _ e => e)
  let j : (Σ i, On (cross (ys (h i)) us)) → (Σ i, On (ys (h i))) × On us :=
    fun y => (⟨y.1,(split y.2).1⟩,(split y.2).2)
  have ji : Function.Injective j := by
    rintro ⟨i,x⟩ ⟨k,y⟩ e
    obtain rfl : i = k := congrArg (fun z => z.1.1) e
    exact congrArg (Sigma.mk i) (split.injective (Prod.ext
      (eq_of_heq (Sigma.mk.inj (congrArg Prod.fst e)).2) (show (split x).2 = (split y).2 from by have e₂ := congrArg Prod.snd e; exact e₂)))
  refine ⟨((v.pair g).input j ji (F':=fun y x =>
    F (h y.1) y.2.val.1 x.1.val * delta y.2.val.2 x.2.val) (fun _ _ => rfl)).output
    split.symm (fun _ _ => rfl),?_⟩
  simp only [Circuit.output,Circuit.input,Circuit.pair,List.length_map,List.length_append]
  exact hv

end Fan

variable {w : Batch} {T U C : Tensor (K hm)} {D E : Rank w → Tensor (K hm)}

def Family (P B d : ℕ) (f : Siblings T D) :=
  Fan P B d True T.xs (fun i => (D i).xs) (fun i => (f.step i).maps.left) ∧
  Fan P B d False T.ys (fun i => (D i).ys) (fun i => (f.step i).maps.right) ∧
  Fan P B d False T.zs (fun i => (D i).zs) (fun i => (f.step i).maps.out)

namespace Family
variable {f : Siblings T D}

theorem prepend (c : Family P B d f) {g : Restriction U T}
    (r : Routing g) (nd : T.Distinct) : Family P B d (f.prepend g) :=
  ⟨c.1.prepend r.1 nd.1,c.2.1.prepend r.2.1 nd.2.1,c.2.2.prepend r.2.2 nd.2.2⟩

theorem post (c : Family P B d f) {g : ∀ i, Restriction (D i) (E i)}
    (r : ∀ i, Routing (g i)) (nd : ∀ i, (D i).Distinct) : Family P B d (f.post g) :=
  ⟨c.1.post (fun i => (r i).1) (fun i => (nd i).1),
    c.2.1.post (fun i => (r i).2.1) (fun i => (nd i).2.1),
    c.2.2.post (fun i => (r i).2.2) (fun i => (nd i).2.2)⟩

theorem keep (c : Family P B d f) [DecidableEq C.X] [DecidableEq C.Y] [DecidableEq C.Z]
    (nd : C.Distinct) : Family P B d (f.keep nd) :=
  ⟨c.1.keep C.xs,c.2.1.keep C.ys,c.2.2.keep C.zs⟩

theorem fork [DecidableEq R] (A : PackedHistory.Active R w) {p a b c r : ℕ}
    (size : (p+1)*r = b+c+a) (small : (p+1)*(b+r+a) ≤ P) (height : 2*(p+1) ≤ 2^B) :
    Family P B w.s (PackedBranch.forks (BinarySplit.laws (K hm) size) A) := by
  refine ⟨Fan.unique (X:=Interpolate.Digits w.s (a+1)),Fan.all ?_,Fan.all ?_⟩
  · exact Fork.input A size small height
  · exact Fork.output A size small height

end Family
end
end ThinMatmul.IntegralAlgebra.VectorBranch
