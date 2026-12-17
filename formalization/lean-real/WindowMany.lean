import WindowBatch
import RouteCompiled
set_option autoImplicit false
set_option cleanup.letToHave false
set_option maxHeartbeats 820000
namespace ThinMatmul.IntegralAlgebra.Recover
open PackedBranch PackedBranch.Parallel
open VectorBranch 
attribute [local instance high] wired
variable {m P B n : ℕ} {hm : 0 < m} {j : Job}

open MultiTensor (Restriction Tensor Maps delta)
abbrev oldTensor (z : Method (K hm) j) (w : ℕ) :=
  parent (K hm) z.second z.pos w j.a j.b j.r
abbrev newTensor (z : Method (K hm) j) (w : ℕ) (q : Bool) :=
  offspring (K hm) z.second q z.n (ReaderSwap.rounded z.second z.n w) j.a j.b j.c

def explicitMaps (z : Method (K hm) j) (w : ℕ) (q : Bool) :
    Maps (oldTensor z w) (newTensor z w q) where
  left := fun (x y : Fin (j.a+1) × Unit) => delta x y
  right := fun y x => right z w ⟨q,y⟩ x
  out := fun y x => out z w ⟨q,y⟩ x

theorem map_eq (z : Method (K hm) j) (w : ℕ) (q : Bool) :
    explicitMaps z w q = ((z.split.routed z.pos w).step q).maps := by
  have hx : (explicitMaps z w q).left = ((z.split.routed z.pos w).step q).maps.left :=
    funext fun x => funext fun y => (same_delta _ _).trans (z.split.wired_left z.pos w q x y).symm
  have hy : (explicitMaps z w q).right = ((z.split.routed z.pos w).step q).maps.right :=
    funext fun y => funext fun x => right_eq z w ⟨q,y⟩ x
  have hz : (explicitMaps z w q).out = ((z.split.routed z.pos w).step q).maps.out :=
    funext fun y => funext fun x => out_eq z w ⟨q,y⟩ x
  have ext {T D : Tensor (K hm)} {a b : Maps T D}
      (x : a.left = b.left) (y : a.right = b.right) (z : a.out = b.out) : a = b := by
    cases a;cases b;congr
  exact ext hx hy hz

def explicitFork (z : Method (K hm) j) (w : ℕ) :
    Parallel.Fork (oldTensor z w) (newTensor z w) where
  step i := ⟨explicitMaps z w i,by rw [map_eq];exact ((z.split.routed z.pos w).step i).valid⟩
  zero i x hx y hy t ht := by
    simp only [map_eq]
    exact (z.split.routed z.pos w).zero i x hx y hy t ht

theorem fork_eq (z : Method (K hm) j) (w : ℕ) :
    explicitFork z w = z.split.routed z.pos w := by
  have ext {T : Tensor (K hm)} {D : Bool → Tensor (K hm)} {f g : Parallel.Fork T D}
      (h : ∀ q, (f.step q).maps = (g.step q).maps) : f = g := by
    have r {D : Tensor (K hm)} {f g : Restriction T D} (e : f.maps = g.maps) : f = g := by
      cases f;cases g;congr
    have e : f.step = g.step := funext fun q => r (h q)
    cases f;cases g;congr
  exact ext (map_eq z w)

def many (z : Method (K hm) j) (w : Fin j.batch.s → ℕ)
    (fit : ∀ i, Routed.Fits P B z (w i)) :
    Together P B j.batch.s (batch j.batch.s (fun i => z.split.routed z.pos (w i))) := by
  have eq := funext fun i => fork_eq z (w i)
  rw [← eq]
  apply joint_batch 
  intro i
  rw [fork_eq]
  exact localRuns z _ (fit i)

end ThinMatmul.IntegralAlgebra.Recover
