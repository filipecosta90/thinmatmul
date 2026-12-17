import ClockStable
import TiltMeshPost
import ThinMatmul.ClockFork
import WindowGroup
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

namespace Direct
open Interpolate (Reorders)
variable {j : Job} {l : List Job} {F G : Shapes s} {H : ℕ} {V : Dots}

/-- Stable matching in at most s² shape comparisons. -/
def align (F G : Shapes s) (e : (List.ofFn F).Perm (List.ofFn G)) :
    {π // Reorders π ∧ F = G ∘ π} :=
  let o := LiveCap.Computed.rootOrder F G e
  ⟨o.index, o.perm, o.exact⟩

def frontOf (a : Layout s j) (tail : Plan s l a.finish G) : {u : Shapes s // a.finish = u} :=
  Plan.casesOn (motive := fun _ F _ _ => {u : Shapes s // F=u}) tail
    (fun {_ G} π _ eq => ⟨G ∘ π,eq⟩)
    (fun b _ => ⟨b.start,rfl⟩)
    (fun b _ => ⟨b.start,rfl⟩)

def nextPerm (a : Layout s j) (tail : Plan s l a.finish G) (h : Rank j.batch) :
    {π // Reorders π ∧ a.next h = a.finish ∘ π} := by
  have p := ClockPlan.perm_next a h
  have e := (frontOf a tail).property
  have r := align (a.next h) (frontOf a tail).val (by rw [← e]; exact p)
  exact ⟨r.val,r.property.1,r.property.2.trans (congrArg (· ∘ r.val) e.symm)⟩

noncomputable def tree (hm : 0 < m) (I : Nat) :
    {jobs : List Job} → {F G : Shapes s} → Plan s jobs F G → (V : Dots) →
    Tree (jobs.map Job.batch) ((config I (times V (inputs jobs)) F).tensor (K hm))
      ((config I (times V (outputs jobs)) G).tensor (K hm))
  | _,_,_,.done π perm eq,V => Tree.leaf (routeRoots (K hm) I (Fits.refl _) perm eq)
  | _,_,_,@Plan.fork _ j l G a tail,V => by
      rw [input_step,output_step]
      apply Tree.branch (a.node (K hm) I (times V (inputs l)))
      intro h
      have t := tree hm I (tail h) (times V j.after)
      rw [shift_step] at t
      exact t
  | _,_,_,@Plan.sort _ j l G a tail,V => by
      rw [input_step,output_step]
      apply Tree.branch (a.node (K hm) I (times V (inputs l)))
      intro h
      have t := tree hm I tail (times V j.after)
      rw [shift_step] at t
      let y := nextPerm a tail h
      exact t.prepend (routeRoots (K hm) I (Fits.refl _) y.property.1 y.property.2)


noncomputable def reader (hm : 0 < m) : Group.Reader (K hm) where
  block {_ _ V F G _ x} q I pos ok := ((tree hm I q (carry V x)).prepend
    (trim (K hm) I F ok.room_exact)).post (fun _ => trim (K hm) I G (ok.fit pos))

end Direct
end ThinMatmul.IntegralAlgebra.Recover
