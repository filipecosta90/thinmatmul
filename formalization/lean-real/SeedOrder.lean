import Adaptive
import LiveChronology

/-! Read a block in chronological order. Suffixes of the block are
the windows whose branch decisions are available at a given cut. -/
namespace ThinMatmul.LiveChart
open PackedBranch
open IntegralAlgebra
open VectorBranch (On Selected)
open ChainRows.Prefix.Machine
open ReaderPolicy WindowPower
open LiveCap (Site)
open PackedHistory (History)
open MultiTensor (delta)
open scoped Classical
set_option maxHeartbeats 1200000
attribute [local instance] Lean.Grind.Semiring.natCast
variable {n d s : ℕ}
    {V : Dots} {jobs : List Job} {F G : Shapes s}
    {q : Plan s jobs F G} {u : Site n d s jobs V}

open Cut
open PackedHistory (Batch Rank Policy execute numbers empty)
open ThinMatmul.Dyadic (Pair level)
open RunClock (Counts State)
open ClockPlan (finish)
open Adaptive (cfg)
open ReaderPolicy.DyadicBlock (itinerary)
open BlockVariance (parts)
open Population (ell)
variable {z : Adaptive} {c : Counts} {a : RunClock.Config} {l : List Batch}
  {ps : List (Piece u F)} {p : Piece u F} {o : Cut.Order u F}

def sequence {k : ℕ} (eq : u.chunk = List.range' k u.chunk.length)
    (size : ∀ i, (F i).x = 2^(k+u.chunk.length))
    (ds : List (List ℕ)) (pre : List ℕ)
    (flat : u.chunk = pre ++ ds.flatten) (subset : ∀ a ∈ ds, a ∈ parts (ell n) u.chunk) :
    {seq : List (Piece u F) // seq.map Sigma.fst = ds ∧ seq.Pairwise (flip Before) ∧
      ∀ a ∈ seq, (moves s n pre).length ≤ a.2.start ∧ a.2.post.length < ds.flatten.length} := by
  match ds with
  | [] => exact ⟨[],rfl,.nil,by simp⟩
  | x :: ds =>
    rw [List.flatten_cons,← List.append_assoc] at flat
    let v₀ := sequence eq size ds (pre++x) flat (fun _ e => subset _ (List.mem_cons_of_mem _ e))
    let v := v₀.val
    obtain ⟨correct,nd,larger⟩ := v₀.property
    let w : Cut u F x := ⟨pre,ds.flatten,k+pre.length,k+u.chunk.length,flat,
      sectionRange (c:=ds.flatten) (by rw [flat] at eq; exact eq),
      by rw [flat,List.length_append,List.length_append]; omega,size,subset _ List.mem_cons_self⟩
    have len : w.stop = (moves s n (pre++x)).length := by
      simp only [Cut.stop,Cut.start,Cut.before,Cut.inside,w,Cut.moves,BlockVariance.blockMoves,
        List.flatMap_append,List.length_append]
    refine ⟨⟨x,w⟩::v,congrArg (x::·) correct,List.pairwise_cons.mpr
      ⟨fun b hb => ⟨len.le.trans (larger b hb).1,(larger b hb).2⟩,nd⟩,?_⟩
    intro b hb
    rw [List.flatten_cons,List.length_append]
    rcases List.mem_cons.mp hb with rfl|hb
    · exact ⟨le_rfl,Nat.lt_add_of_pos_left (part_pos (Population.ell_pos n) _ _ w.member)⟩
    · refine ⟨le_trans ?_ (larger b hb).1,(larger b hb).2.trans_le (Nat.le_add_left _ _)⟩
      simp [Cut.moves,BlockVariance.blockMoves,List.flatMap_append]


def intervals {n s : ℕ} {jobs : List Job} {V : Dots} {d : ℕ} (u : Site n d s jobs V) :=
  (((parts (ell n ^ 2) u.bands).reverse)[u.before.length]?).getD []
theorem chunk_eq : @Site.chunk = @intervals := rfl
attribute [local csimp] chunk_eq

theorem intervalH (mark : LiveCap.Marked (cfg n z) u.chunk q) :
    let lo := Nat.log 2 (G ⟨0,u.hs⟩).x
    u.chunk = List.range' lo u.chunk.length ∧ ∀ i, (F i).x = 2^(lo + u.chunk.length) := by
  obtain ⟨k,eq,_,size,back,_⟩ := mark.policy
  simp only [back,Nat.log_pow (by decide : 1 < 2)]
  exact ⟨eq,size⟩

def chronology (mark : LiveCap.Marked (cfg n z) u.chunk q) :
    {o : Cut.Order u F // o.seq.reverse.Pairwise Before} := by
  let v := sequence (intervalH mark).1 (intervalH mark).2 (parts (ell n) u.chunk) []
    (by rw [List.nil_append,BlockVariance.parts_flat (Population.ell_pos _)]) (fun _ h => h)
  exact ⟨⟨v.val,v.property.1,v.property.2.1.imp (fun h => h.1)⟩,List.pairwise_reverse.mpr v.property.2.1⟩
end ThinMatmul.LiveChart
