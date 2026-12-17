import Adaptive
import LiveHistory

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
noncomputable section
attribute [local instance] Lean.Grind.Semiring.natCast
variable {n d s I m : ℕ} {hm : 0 < m}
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

def Before (p r : Piece u F) := Starts r p ∧ p.2.post.length < r.2.post.length

theorem part_pos {α : Type} {w : ℕ} (hw : 0 < w) (a b : List α)
    (h : b ∈ parts w a) : 0 < b.length := by
  cases w with
  | zero => omega
  | succ w =>
    unfold parts at h
    generalize a.length = t at h
    induction t generalizing a with
    | zero => exact False.elim (List.not_mem_nil h)
    | succ t ih =>
      cases a with
      | nil => exact False.elim (List.not_mem_nil h)
      | cons x xs =>
        change b ∈ (x::xs.take w) :: _ at h
        rcases List.mem_cons.mp h with rfl|h
        · exact Nat.succ_pos _
        · exact ih (xs.drop w) h

theorem chronological_aux {k : ℕ} (eq : u.chunk = List.range' k u.chunk.length)
    (size : ∀ i, (F i).x = 2^(k+u.chunk.length))
    (ds : List (List ℕ)) (pre : List ℕ)
    (flat : u.chunk = pre ++ ds.flatten) (subset : ∀ a ∈ ds, a ∈ parts (ell n) u.chunk) :
    ∃ seq : List (Piece u F), seq.map Sigma.fst = ds ∧ seq.Pairwise (flip Before) ∧
      ∀ a ∈ seq, (moves s n pre).length ≤ a.2.start ∧ a.2.post.length < ds.flatten.length := by
  induction ds generalizing pre with
  | nil => exact ⟨[],rfl,.nil,by simp⟩
  | cons x ds ih =>
    rw [List.flatten_cons,← List.append_assoc] at flat
    obtain ⟨v,correct,nd,larger⟩ := ih (pre++x) flat (fun _ e => subset _ (List.mem_cons_of_mem _ e))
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

theorem chronological (mark : LiveCap.Marked (cfg n z) u.chunk q) :
    ∃ o : Cut.Order u F, o.seq.reverse.Pairwise Before := by
  obtain ⟨k,eq,_,size,_⟩ := mark.policy
  obtain ⟨seq,a,b,_⟩ := chronological_aux eq size (parts (ell n) u.chunk) []
    (by rw [List.nil_append,BlockVariance.parts_flat (Population.ell_pos _)]) (fun _ h => h)
  exact ⟨⟨seq,a,b.imp (fun h => h.1)⟩,List.pairwise_reverse.mpr b⟩

def ticks (p : Piece u F) := itinerary (level n) p.2.base p.1.length

theorem ticks_eq (p : Piece u F) : ticks p = ZeroTilt.pairs n p.1 := by
  conv_rhs => rw [p.2.ordered]
  rfl

theorem total (o : Cut.Order u F) :
    o.seq.reverse.flatMap ticks = ZeroTilt.pairs n u.chunk := by
  have h : (o.seq.map Sigma.fst).flatten = u.chunk := by
    rw [o.cover,BlockVariance.parts_flat (Population.ell_pos n)]
  conv_rhs => rw [← h]
  rw [← LiveCap.merged,← List.map_reverse,List.flatMap_map]
  exact congrArg (fun g => o.seq.reverse.flatMap g) (funext ticks_eq)

end
end ThinMatmul.LiveChart
