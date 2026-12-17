import Adaptive
import LiveHit
namespace ThinMatmul.LiveCap.Inventory
open ThinMatmul.Dyadic (Pair)
open PackedBranch (Job Shapes Dots Layout Plan)
open PackedBranch.Parallel (Method Flow Split)
open LiveChart (First chooseDeck weave peel classes)
open MultiState (Shape scheduled)
open IntegralAlgebra (K)
open Adaptive (cfg)
open PackedHistory (Rank History Policy Batch)
noncomputable section
variable {n d m s k I : ℕ} {hm : 0 < m} {A V W : Dots} {F G : Shapes s}
  {full pre es rs ts : List Stamp} {e : Stamp} {z : Adaptive}
  {j : Job} {u : Method (K hm) j} {x : Board s n k (full ++ ts) A}

namespace Inside
variable {y : Board s n k (es ++ ts) V} (b : Inside z x es y)

theorem unpack_hit (i : Fin 3) (v : Fin (V i)) :
    b.Hit i (b.unpack i v).1.1 (b.unpack i v).2.1 := ⟨_,rfl⟩

theorem unpack_full (i : Fin 3) (a : Spare (x i)) (d : Deck s full)
    (w : Fields (y i).w) (ok : b.Hit i a.1 d) :
    ∃ v, b.unpack i v = (a,d,w) := by
  obtain ⟨⟨p,c⟩,eq⟩ := ok
  refine ⟨(shell (y i)).symm ((p,a.2),c,w),?_⟩
  change (let a := shell (y i) ((shell (y i)).symm ((p,a.2),c,w))
          let q := b.pull i (a.1.1,a.2.1)
          ((q.1,a.1.2),q.2,a.2.2)) = _
  simp [eq]

theorem reach_back (v : First I V G) :
    b.Reach (b.back I G v).1 (b.back I G v).2.1 := by
  let two := b.unpack 2 v.val.2.1
  let one := b.unpack 1 v.val.2.2.1
  let D := weave z s full (two.2.1,one.2.1)
  change b.Hit 2 two.1.1 ((weave z s full).symm D).1 ∧
         b.Hit 1 one.1.1 ((weave z s full).symm D).2
  rw [show (weave z s full).symm D = _ from (weave z s full).symm_apply_apply _]
  exact ⟨b.unpack_hit 2 _,b.unpack_hit 1 _⟩

theorem back_full (G : Shapes s) (a : Waiting I x) (d : Deck s full) (u : Fields (y 1).w)
    (v : Fields (y 2).w) (M : Fields (Shape.x ∘ G)) (ok : b.Reach a d) :
    ∃ p, b.back I G p = (a,d,u,v,M) := by
  let D := (weave z s full).symm (d,a.2.2.2)
  obtain ⟨j,hj⟩ := b.unpack_full 2 a.2.1 D.1 v ok.1
  obtain ⟨i,hi⟩ := b.unpack_full 1 a.2.2.1 D.2 u ok.2
  refine ⟨(rawRows I V G).symm (a.1,j,i,M),?_⟩
  change (let p := rawRows I V G ((rawRows I V G).symm (a.1,j,i,M))
          let w := b.unpack 2 p.2.1
          let u := b.unpack 1 p.2.2.1
          let z := weave z s full (w.2.1,u.2.1)
          ((p.1,w.1,u.1,z.2),z.1,u.2.2,w.2.2,p.2.2.2)) = _
  simp only [Equiv.apply_symm_apply,hj,hi]
  rw [show weave z s full (D.1,D.2) = _ from (weave z s full).apply_symm_apply _]

end Inside
end
end ThinMatmul.LiveCap.Inventory
