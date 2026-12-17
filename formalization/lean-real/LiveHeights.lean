import Adaptive
import LiveDeckSplit
import LiveMapSite

/-! The numbered windows tile the entire logarithmic length interval.
In particular the exit dimension at any ticket is exactly the input
dimension of the next ticket. -/
namespace ThinMatmul.LiveChart
open ThinMatmul.Dyadic (Pair)
open PackedBranch (Job Shapes Dots)
open ReaderPolicy.Residues (Physical)
open ReaderResidue (Digits Shape)
open BlockVariance (Tuple)
open LiveCap (Stamp Site)
open LiveCap.Inventory (Board Waiting Deck Fields baseWidths Current expose stamps shell)
noncomputable section
variable {n d s k I m U L : ℕ} {V A : Dots} {F G : Shapes s}
    {jobs : List Job} {u : Site n d s jobs V} {ls : List ℕ}
    {rs ts : List Stamp} {z : Adaptive} {ps : List (Shape n)}

open LiveCap (Marked)
open LiveCap.Inventory (sheets sheets_length)
open Cut (Piece)
open Adaptive (cfg)
open PackedBranch (Plan)
open BlockVariance (parts)
open Population (ell)
variable {q : Plan s jobs F G} {ps : List (Piece u F)} {o : Cut.Order u F}

def Heights (lo : ℕ) : ℕ → List (Piece u F) → Prop
  | hi,[] => hi = lo
  | hi,p::ps => hi = p.2.base+p.1.length ∧ Heights lo p.2.base ps

def bandsOf (ps : List (Piece u F)) := (ps.reverse.map Sigma.fst).flatten

theorem height_range {lo : ℕ}
    (range : bandsOf ps = List.range' lo (bandsOf ps).length) :
    Heights lo (lo+(bandsOf ps).length) ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have eq : bandsOf (p::ps) = bandsOf ps ++ p.1 := by simp [bandsOf]
    rw [eq,List.length_append,← List.range'_append,one_mul] at range
    obtain ⟨before,after⟩ := List.append_inj range (by simp)
    have pos := part_pos (Population.ell_pos n) _ _ p.2.member
    have start : p.2.base = lo+(bandsOf ps).length := by
      have same := p.2.ordered.symm.trans after
      cases e : p.1.length with
      | zero => omega
      | succ t =>
        rw [e,List.range'_succ,List.range'_succ] at same
        exact (List.cons.inj same).1
    rw [Heights,eq,List.length_append,start,Nat.add_assoc]
    exact ⟨rfl,ih before⟩

theorem heights (h : Marked (cfg n z) u.chunk q) (o : Cut.Order u F) :
    ∃ lo hi : ℕ, (∀ i, (F i).x=2^hi) ∧ (∀ i, (G i).x=2^lo) ∧
      Heights lo hi o.seq.reverse := by
  obtain ⟨lo,range,_,size,finish,_⟩ := h.policy
  refine ⟨lo,lo+u.chunk.length,size,finish,?_⟩
  have full : bandsOf o.seq.reverse = u.chunk := by
    rw [bandsOf,List.reverse_reverse,o.cover,BlockVariance.parts_flat (Population.ell_pos n)]
  rw [← full]
  apply height_range
  rw [full]
  exact range

theorem window_pos (u : Site n d s jobs V) :
    0 < LiveCap.Inventory.windows n u.chunk := by
  have v := part_pos (Nat.pow_pos (Population.ell_pos n)) _ _ u.short.1
  unfold LiveCap.Inventory.windows
  by_contra! h
  have z := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h)
  have e := BlockVariance.parts_flat (Population.ell_pos n) u.chunk
  rw [z,List.flatten_nil] at e
  rw [← e] at v
  contradiction

theorem sheet_order (o : Cut.Order u F) :
    sheets n u.chunk = o.seq.reverse.map (fun p => stamps n p.1) := by
  rw [sheets,← o.cover,← List.map_reverse,List.map_map]
  rfl

theorem seq_positive (o : Cut.Order u F) : 0 < o.seq.reverse.length := by
  have h := window_pos u
  rwa [← sheets_length,sheet_order o,List.length_map] at h

end
end ThinMatmul.LiveChart
