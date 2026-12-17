import TiltMeshOrient

set_option autoImplicit false
set_option cleanup.letToHave false
set_option maxHeartbeats 1250000
set_option maxRecDepth 4900
namespace ThinMatmul.IntegralAlgebra.Recover
open VectorBranch
open MultiTensor (Tensor Restriction delta)
open PackedHistory (Batch Rank Active History)
open PackedRestriction (Siblings Node Tree)
open PackedBranch
attribute [local instance high] wired
variable {m P B I Q V D s t d a b c r p n u v : ℕ} {hm : 0 < m}
    {w : Batch} {R : Type} [DecidableEq R]


variable {l : List Batch} {T C U : Tensor (K hm)}
open Panel (total total_congr)
namespace Reading
variable {a : Fin 3} {X Y Z : Type} {xs : List X} {ys : List Y} {zs : List Z}

@[macro_inline] def post {F : History l → Y → X → K hm} {G : History l → Z → Y → K hm}
    (c : Reading P B a xs ys F) (r : ∀ i, Wire ys zs (G i)) (nd : ys.Nodup) :
    Reading P B a xs zs (fun h z x => total ys (fun y => G h z y * F h y x)) := by
  intro x
  let k := fun z : Σ _ : Selected a x, On zs => (⟨z.1,(r z.1.val).1 z.2⟩ : Σ _ : Selected a x, On ys)
  refine (c x).input k ?_ ?_
  · rintro ⟨i,y⟩ ⟨j,z⟩ e
    obtain rfl : i = j := congrArg Sigma.fst e
    exact congrArg (Sigma.mk i) ((r _).2.1 (eq_of_heq (Sigma.mk.inj e).2))
  · rintro ⟨i,z⟩ u
    classical
    refine Eq.trans (MultiTensor.pick _ nd _ ((r i.val).1 z).property
      (fun y => F i.val y u.val)).symm ?_
    exact total_congr _ fun y _ => congrArg (· * _) ((r i.val).2.2 z y).symm
end Reading

@[macro_inline] def Compiled.post {f : Tree l T C} {g : History l → Restriction C U}
    (c : Compiled P B f) (r : ∀ i, Routing (g i)) (nd : C.Distinct) :
    Compiled P B (f.post g) :=
  ⟨Reading.post c.1 (fun i => (r i).1) nd.1,Reading.post c.2.1 (fun i => (r i).2.1) nd.2.1,
    Reading.post c.2.2 (fun i => (r i).2.2) nd.2.2⟩

end ThinMatmul.IntegralAlgebra.Recover
