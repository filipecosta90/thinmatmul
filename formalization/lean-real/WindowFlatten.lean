import WindowRouting
set_option autoImplicit false
set_option cleanup.letToHave false
namespace ThinMatmul.IntegralAlgebra.Recover
open VectorBranch (On same_delta)
open MultiTensor (Tensor Restriction delta)
open PackedHistory (Batch Rank Active)
open PackedRestriction (Siblings)
open PackedBranch PackedBranch.Parallel
attribute [local instance high] wired
variable {m P B l d s I Q V U W n a b c r : ℕ} {hm : 0 < m}
  {t : Batch} {j : Job} {R : Type}


@[macro_inline] def extract_image {X Y : Type} [DecidableEq Y] {xs : List X} {ys : List Y}
    {F : Y → X → K hm}
    (f : X → Y) (full : ∀ i, i ∈ xs) (hit : ∀ y ∈ ys, ∃ i, f i = y)
    (eq : ∀ i x, F (f i) x = @delta _ _ _ (fun a b => Classical.propDecidable (a = b)) i x) :
    Wire xs ys F := by
  have good (y : On ys) : (probe xs f y.val).isSome := by
    obtain ⟨i,hi⟩ := hit _ y.property
    obtain ⟨j,hj⟩ := probe_hit (full i) hi
    rw [hj]; rfl
  let j (y : On ys) : On xs := ⟨(probe xs f y.val).get (good y),full _⟩
  have back (y : On ys) : f (j y).val = y.val := probe_some (Option.some_get (good y)).symm
  refine ⟨j,fun i k e => Subtype.ext ((back i).symm.trans ((congrArg (fun a => f a.val) e).trans
    (back k))),fun y x => ?_⟩
  exact (congrArg (fun t => F t x) (back y).symm).trans (eq _ _)

open MultiTensor (mem_pair)
open MultiState (held_mem reader_mem)
open Copies (combine)
variable {T : Tensor (K hm)} {v : ℕ} {a : MultiState.Block s}
  {g : Stack T v a.active}

def flattened (hg : g.closed) (I Q : ℕ) : Routing (g.flatten I Q) := by
  have all (j : Fin I × Fin Q) : j ∈ (PackedBranch.reserve (K hm) I Q).ys :=
    mem_pair (List.mem_finRange _) (List.mem_finRange _)
  letI : DecidableEq (BatchCanonical.Held I s) := inferInstanceAs (DecidableEq (Fin I × (Fin s → ℕ)))
  letI : DecidableEq (BatchCanonical.Reader I (Q*v) s) := inferInstanceAs (DecidableEq (Fin I × Fin (Q*v) × (Fin s → ℕ)))
  letI : DecidableEq (Stack.base (K hm) I (Q*v) a).X := inferInstanceAs (DecidableEq (BatchCanonical.Held I s))
  letI : DecidableEq (Stack.base (K hm) I (Q*v) a).Y := inferInstanceAs (DecidableEq (BatchCanonical.Reader I (Q*v) s))
  letI : DecidableEq (Stack.base (K hm) I (Q*v) a).Z := inferInstanceAs (DecidableEq (BatchCanonical.Reader I (Q*v) s))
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

def take (hg : g.closed) (I : ℕ) (room : Q*v ≤ V) : Routing (g.take I room) := by
  have cast : Function.Injective (Stack.castDot (s:=s) (I:=I) room) := by
    intro x y hxy
    simp only [Stack.castDot,Prod.mk.injEq,PackedBranch.cast_eq] at hxy
    exact Prod.ext hxy.1 (Prod.ext hxy.2.1 hxy.2.2)
  simp only [Routing,Stack.take,MultiTensor.route]
  exact ⟨Wire.make g.sendX (fun x _ => held_mem.mpr (g.x.bound x.1))
      (fun _ _ _ _ e => Stack.injX hg e) (fun _ _ => same_delta _ _),
    Wire.make (Stack.castDot room ∘ g.sendY) (fun x _ => reader_mem.mpr (g.y.bound x.1))
      (fun _ _ _ _ e => Stack.injY hg (cast e)) (fun _ _ => same_delta _ _),
    Wire.make (Stack.castDot room ∘ g.sendZ) (fun x _ => reader_mem.mpr (g.z.bound x.1))
      (fun _ _ _ _ e => Stack.injZ hg (cast e)) (fun _ _ => same_delta _ _)⟩

end ThinMatmul.IntegralAlgebra.Recover
