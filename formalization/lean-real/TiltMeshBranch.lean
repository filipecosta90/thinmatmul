import TiltMeshAlign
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

attribute [local csimp] ChainRows.Runtime.updates update
open Interpolate (Reorders)
theorem transfer {l : List Batch} {T C T' C' : Tensor (K hm)}
    {f : Tree l T C} {g : Tree l T' C'} (P B : ℕ) (x : T = T') (y : C = C') (e : HEq g f) :
    Compiled P B f = Compiled P B g := by
  subst T' C'
  rw [eq_of_heq e]

noncomputable def graft (hm : 0 < m) (I : ℕ) (V : Dots) (a : Layout s j) (b : Shapes s)
    (tail : Plan s l b G) (σ : ∀ h, {π // Reorders π ∧ a.next h = b ∘ π}) :
    Tree ((j::l).map Job.batch) ((config I (times V (inputs (j::l))) a.start).tensor (K hm))
      ((config I (times V (outputs (j::l))) G).tensor (K hm)) := by
  rw [input_step, output_step]
  apply Tree.branch (a.node (K hm) I (times V (inputs l)))
  intro h
  have t := tree hm I tail (times V j.after)
  rw [shift_step] at t
  exact t.prepend (routeRoots (K hm) I (Fits.refl _) (σ h).property.1 (σ h).property.2)

theorem graft_eq (hm : 0 < m) (I : ℕ) (V : Dots) (a : Layout s j) (tail : Plan s l a.finish G)
    (b : Shapes s) (e : a.finish = b) :
    tree hm I (.sort a tail) V = graft hm I V a b (e ▸ tail) (e ▸ nextPerm a tail) := by
  subst b
  rw [tree]
  rfl

def merge (I : ℕ) (V : Dots) (a : Layout s j) (b : Shapes s) (tail : Plan s l b G)
    (σ : ∀ h, {π // Reorders π ∧ a.next h = b ∘ π})
    (c : Compiled P B (tree hm I tail (times V j.after))) (small : (j.p+3)*(j.p+1) ≤ P ∧ 2*(j.p+1) ≤ 2^B) :
    Compiled P B (graft hm I V a b tail σ) := by
    letI := dx (hm:=hm) (config I (times (times V (inputs l)) j.before) a.start)
    letI := dy (hm:=hm) (config I (times (times V (inputs l)) j.before) a.start)
    letI := dz (hm:=hm) (config I (times (times V (inputs l)) j.before) a.start)
    rw [graft]
    refine cast (transfer P B ?_ ?_ ((mpr_h ..).trans (mpr_h ..))) ?_
    · rw [input_step]
    · rw [output_step]
    · apply Compiled.branch
      · exact acceptedNode a I _ small
      · intro h
        letI := dx (hm:=hm) (config I (times (times V (inputs l)) j.after) (a.next h))
        letI := dy (hm:=hm) (config I (times (times V (inputs l)) j.after) (a.next h))
        letI := dz (hm:=hm) (config I (times (times V (inputs l)) j.after) (a.next h))
        apply Compiled.prepend
        · refine cast (transfer P B ?_ rfl (mp_h ..)) c
          rw [shift_step]
        · exact Routing.roots ..
        · exact MultiState.Config.distinct _
      · exact fun _ => MultiState.Config.distinct _

def compiled {l : List Job} {F G : Shapes s} (q : Plan s l F G) (I : ℕ) (V : Dots)
    (small : ∀ j ∈ l, (j.p+3)*(j.p+1) ≤ P ∧ 2*(j.p+1) ≤ 2^B) :
    Compiled P B (tree hm I q V) := by
  match q with
  | .done π perm eq =>
    rw [tree]
    exact Compiled.leaf (Routing.roots I _ perm eq)
  | @Plan.fork _ j l G a tail =>
    letI := dx (hm:=hm) (config I (times (times V (inputs l)) j.before) a.start)
    letI := dy (hm:=hm) (config I (times (times V (inputs l)) j.before) a.start)
    letI := dz (hm:=hm) (config I (times (times V (inputs l)) j.before) a.start)
    rw [tree]
    refine cast (transfer P B ?_ ?_ ((mpr_h ..).trans (mpr_h ..))) ?_
    · rw [input_step]
    · rw [output_step]
    · apply Compiled.branch
      · exact acceptedNode a I _ (small j List.mem_cons_self)
      · intro h
        refine cast (transfer P B ?_ rfl (mp_h ..)) (compiled (tail h) I (times V j.after)
          (fun k h => small k (List.mem_cons_of_mem _ h)))
        rw [shift_step]
      · exact fun _ => MultiState.Config.distinct _
  | @Plan.sort _ j l G a tail =>
    let r := frontOf a tail
    rw [graft_eq hm I V a tail r.val r.property]
    apply merge
    · exact compiled (r.property ▸ tail : Plan s l r.val G) I (times V j.after)
            (fun k h => small k (List.mem_cons_of_mem _ h))
    · exact small j List.mem_cons_self
termination_by l.length

end Direct
end ThinMatmul.IntegralAlgebra.Recover
