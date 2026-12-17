import ChainRouteProfile

/-! The actual clock split and the branch ledger have the same
incoming, rounded and returned widths and the same class. Every
retained column has a physical address in this split. -/
namespace ThinMatmul.RunClock.Config
open BlockVariance BlockVariance.Reader ReaderPolicy ReaderPolicy.DyadicBlock ReaderPolicy.Shared
open ReaderResidue (Shape Safe)
open PackedHistory (History execute Rank)
open PackedBranch (Job Layout)
open PackedBranch.Parallel (Method Split)
open LiveCap.Inventory
universe u
variable {s b m : Nat} {c : Counts} {hm : 0 < m} {j : Job} (a : Config)
    (K : Type u) [Lean.Grind.CommRing K] (b₀ r : Nat) (hn : 4 ≤ a.n) (hr : 2^b ≤ a.n)
    (ps : List (Shape a.n)) (w : State s c) (held : Held)
    (short : r ≤ Population.ell a.n) (size : ps.length = s)
    (entry : ∀ z ∈ ps, Entry b b₀ r z) (large : ∀ z ∈ ps, a.n^92 ≤ least z)

include short size entry large in
theorem profile_split {x : Reader K a.n} (i : Cursor x (a.readers K b₀ r hn hr ps))
    (k : Fin x.m) (q : Word (a.readers K b₀ r hn hr ps))
    (v : History (a.routed K b₀ r hn hr ps w held).batches)
    (valid : (a.routed K b₀ r hn hr ps w held).Valid q v)
    (A : Layout s j) (U : Method (IntegralAlgebra.K hm) j) (h : Rank j.batch)
    (p : Fin j.batch.s) (atRoot : i.index = (A.position p).val)
    (f : Frame ℕ) (hit : ideal (a.routed K b₀ r hn hr ps w held).policy v [] k.val = some f)
    (batch : f.batch = j.batch) (roots : f.roots = A.active.roots.map Fin.val)
    (rank : (execute (a.routed K b₀ r hn hr ps w held).policy v)[k.val]?.getD [] =
      (A.active.exchange h).map Fin.val)
    (digits : (x.D.second k,x.D.n k) = (U.second,U.n)) (read : 0 ≠ j.batch.held) :
    let S := a.routed K b₀ r hn hr ps w held
    let b := Split.bits A.active h p
    let ws := a.widths b₀ r hr w v k.val (axis j.batch)
    ∃ c : Safe x.D k, ∃ live : S.pick i k q = some c,
      (i.label q k).fst = b ∧ c.toChoice.activeSize = ws (A.position p) ∧
      c.toChoice.active.shape.v = ReaderSwap.rounded U.second U.n (ws (A.position p)) ∧
      (c.child b).v = exitWidths A U ws h (A.position p) ∧
      S.current i q (k.val+1) = c.child b ∧
      ∀ t : S.Returned q, ∃ y j' r' z,
        c.toChoice.active.site.flag (i.label q) j' b = i.label q ∧
        i.read (S.land q t) =
          c.outgoing (S.rounds i k q) (i.label q) y j' r' b z (S.selected i k q c live) := by
  let S := a.setup K b₀ r hn hr ps w held
  have reads : f.reads S.leg i.index := by
    rw [Frame.reads,batch,roots,atRoot]
    exact ⟨read,active_mem A p⟩
  have src := (S.oriented.exact_source i k q v valid f).mpr ⟨hit,reads⟩
  have room := (a.routed_guard K b₀ r hn hr ps w held short size entry i).1 q k f src
  let c := S.oriented.safe i k f (S.oriented.current i q k.val) room
  obtain ⟨live,width,step⟩ := S.selected_width i k q v rfl valid f hit reads room
  have bit : S.exchangeBit i k v = Split.bits A.active h p := by
    unfold Setup.exchangeBit
    rw [atRoot]
    exact (congrArg (fun l => decide ((A.position p).val ∈ l)) rank).trans (marked A h p)
  have seen : (i.label q k).fst = Split.bits A.active h p := by
    rw [← bit,Bool.eq_iff_iff]
    unfold Setup.exchangeBit
    rw [decide_eq_true_eq]
    exact S.oriented.exact_class i k q v valid f src
  have raw : c.toChoice.activeSize = a.widths b₀ r hr w v k.val (axis j.batch) (A.position p) := by
    rw [batch] at width
    exact width.trans (a.profile_width K b₀ r hn hr ps w held short size entry large
      i q v valid k.val (Nat.le_of_lt k.isLt) _ _ atRoot).symm
  rw [bit] at step
  obtain ⟨ds,dn⟩ := Prod.mk.inj digits
  refine ⟨c,live,seen,raw,?_,?_,step,?_⟩
  · change ReaderSwap.rounded (x.D.second k) (x.D.n k) c.toChoice.activeSize = _
    rw [ds,dn,raw]
  · rw [active_eq]
    change ReaderSwap.next (x.D.second k) _ (x.D.n k)
      (ReaderSwap.rounded (x.D.second k) (x.D.n k) c.toChoice.activeSize) = _
    rw [ds,dn,raw]
  · intro t
    rw [← seen]
    exact S.oriented.land_address q t i k c live

end ThinMatmul.RunClock.Config
