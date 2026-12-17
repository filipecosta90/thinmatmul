import RouteDense
import RouteFlatten
namespace ThinMatmul.IntegralAlgebra.VectorBranch.Routed
open MultiTensor (Tensor Restriction delta)
open PackedHistory (Batch Rank Active)
open PackedRestriction (Siblings)
open PackedBranch PackedBranch.Parallel
noncomputable section
open Classical
variable {m P B l d s I Q V U W n a b c r : ℕ} {hm : 0 < m}
  {t : Batch} {j : Job} {R : Type}


open MultiState (Config)
variable {e : Bool}

theorem canonical [DecidableEq R] (A : Active R t)
    (S : Parallel.Split (K hm) (n+1) (ReaderSwap.p e n) a b c r)
    (hn : 0 < n) (I : ℕ) (w : Fin t.s → ℕ)
    (room : Q*(List.ofFn (fun i => capacity e n (w i))).prod ≤ V)
    (small : ∀ i, Joint P B 1 (S.routed hn (w i)).step) :
    Family P B t.s (Parallel.canonical S hn I Q A w room) := by
  let before := Parallel.before (t:=t) (K hm) e hn a b r w
  apply post
  · apply Family.prepend
    · exact (family A (fun i => S.routed hn (w i)) small before.x.cover before.y.cover
        before.z.cover).keep _
    · exact take (before_closed (t:=t) (K hm) e hn a b r w) I room
    · exact before.distinct.prod (PackedBranch.reserve_nd I Q)
  · exact fun h => flattened (after_closed (K hm) e n a b c w A h) I Q
  · exact fun h => (Parallel.after (K hm) e n a b c w A h).distinct.prod
      (PackedBranch.reserve_nd I Q)

theorem configurations [DecidableEq R] (A : Active R t)
    (S : Parallel.Split (K hm) (n+1) (ReaderSwap.p e n) a b c r)
    (hn : 0 < n) (I U W : ℕ) (w : Fin t.s → ℕ)
    (room : Q*(List.ofFn (fun i => capacity e n (w i))).prod ≤ V)
    (π : MultiState.Split s t.s l) (rest : Shapes l)
    (small : ∀ i, Joint P B 1 (S.routed hn (w i)).step) :
    Family P B t.s (Parallel.configurations S hn I U Q W A w room π rest) := by
  apply Family.post
  · apply Family.prepend
    · exact (canonical A S hn I w room small).keep _
    · exact Routing.isolate ..
    · exact MultiState.separated_nd (K:=K hm) I U V W (MultiState.parent t.s a b r) rest
  · exact fun _ => Routing.restore ..
  · exact fun h => MultiState.separated_nd (K:=K hm) I U _
      W (MultiState.child a b c (A.labels h)) rest

theorem method (z : Method (K hm) j) (a : PackedBranch.Layout s j) (I : ℕ) (V : Dots)
    (Q : ℕ) (w : Fin j.batch.s → ℕ) (room : Q*z.cost w ≤ V j.batch.held)
    (small : ∀ i, Fits P B z (w i)) :
    Oriented P B (z.node a I V Q w room) := by
  have ok := configurations a.active z.split z.pos I (dotU j.batch j.sw V)
    (dotW j.batch j.sw V) w room a.split a.rest (fun i => one z (small i))
  apply Oriented.transport (Oriented.orient j.sw ok)
  · have pre : place j.batch V (V j.batch.held) = V := by
      funext i
      unfold place
      split <;> simp_all
    exact congrArg (fun z => Config.tensor z (K hm))
      ((placed ..).trans (congrArg (fun x => config I x a.start) pre))
  · funext h
    exact congrArg (fun z => Config.tensor z (K hm)) (placed ..)
  · unfold Method.node
    exact mp_h ..

variable {D : Dots}

theorem core (f : Frame (K hm) j D) (I : ℕ) (a : PackedBranch.Layout s j)
    (small : ∀ i, Fits P B f.method (f.widths i)) :
    Oriented P B (f.core I a) := by
  apply Oriented.transport
    (method f.method a I f.entry f.Q f.widths (Nat.le_of_eq f.entry_eq.symm) small)
  · rfl
  · funext h
    rw [f.leave_eq]
  · unfold Frame.core
    exact mp_h ..

end
end ThinMatmul.IntegralAlgebra.VectorBranch.Routed
