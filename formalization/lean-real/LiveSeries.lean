import Adaptive
import LiveOrdered

/-! Cut the actual block in order. All ranks use this sequence, but
only the current word of held ranks determines the instructions. -/
namespace ThinMatmul.LiveChart.Cut
open PackedBranch (Job Dots Shapes)
open Population (ell)
open LiveCap (Site)
open ThinMatmul.Dyadic (level Pair)
open ReaderPolicy ReaderPolicy.DyadicBlock
open ReaderResidue (Iso)
open BlockVariance (Tuple)
open IntegralAlgebra
open VectorBranch (On)
open ChainRows.Prefix.Machine
open ChainRows.Prefix.Machine.Live (Instructions applyProgram program)
open RunClock (Counts State)
open scoped Classical
noncomputable section
attribute [local instance] Lean.Grind.Semiring.natCast
variable {n d s I m : ℕ} {X : Type} {xs : List X}
    {V : Dots} {jobs : List Job} {F : Shapes s}
    {u : Site n d s jobs V} {ls : List ℕ} (t : Cut u F ls)

open BlockVariance (parts)
open PackedHistory (Batch History)
variable {G : Shapes s} {q : PackedBranch.Plan s jobs F G}
    {f : Tuple u.word × Fin (u.passive I F) ≃ On xs} {l : List Batch}

abbrev Piece (u : Site n d s jobs V) (F : Shapes s) := Σ ds, Cut u F ds

def Starts (a b : Piece u F) := a.2.stop ≤ b.2.start

theorem partition_aux {k : ℕ} (eq : u.chunk = List.range' k u.chunk.length)
    (size : ∀ i, (F i).x = 2^(k+u.chunk.length))
    (ps : List (List ℕ)) (pre : List ℕ)
    (flat : u.chunk = pre ++ ps.flatten) (subset : ∀ a ∈ ps, a ∈ parts (ell n) u.chunk) :
    ∃ seq : List (Piece u F), seq.map Sigma.fst = ps ∧ seq.Pairwise Starts ∧
      ∀ a ∈ seq, (moves s n pre).length ≤ a.2.start := by
  induction ps generalizing pre with
  | nil => exact ⟨[],rfl,.nil,by simp⟩
  | cons x ps ih =>
    rw [List.flatten_cons,← List.append_assoc] at flat
    obtain ⟨a,correct,nd,larger⟩ := ih (pre++x) flat (fun _ e => subset _ (List.mem_cons_of_mem _ e))
    let w : Cut u F x := ⟨pre,ps.flatten,k+pre.length,k+u.chunk.length,flat,
      sectionRange (c:=ps.flatten) (by rw [flat] at eq; exact eq),
      by rw [flat,List.length_append,List.length_append]; omega,size,subset _ List.mem_cons_self⟩
    have len : w.stop = (moves s n (pre++x)).length := by
      simp only [stop,start,before,inside,w,moves,BlockVariance.blockMoves,
        List.flatMap_append,List.length_append]
    refine ⟨⟨x,w⟩::a,congrArg (x::·) correct,List.pairwise_cons.mpr
      ⟨fun b hb => len.le.trans (larger b hb),nd⟩,?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl|hb
    · exact le_rfl
    refine le_trans ?_ (larger b hb)
    simp [moves,BlockVariance.blockMoves,List.flatMap_append]

structure Order (u : Site n d s jobs V) (F : Shapes s) where
  seq : List (Piece u F)
  cover : seq.map Sigma.fst = parts (ell n) u.chunk
  order : seq.Pairwise Starts

theorem order {z : Adaptive} (mark : LiveCap.Marked (Adaptive.cfg n z) u.chunk q) :
    Nonempty (Order u F) := by
  obtain ⟨k,eq,_,size,_⟩ := mark.policy
  obtain ⟨seq,a,b,_⟩ := partition_aux eq size (parts (ell n) u.chunk) []
    (by rw [List.nil_append,BlockVariance.parts_flat (Population.ell_pos _)]) (fun _ h => h)
  exact ⟨⟨seq,a,b⟩⟩

abbrev Script (f : Tuple u.word × Fin (u.passive I F) ≃ On xs) (l : List Batch) :=
  ∀ p : Piece u F, History l → p.2.Pass f

def run (m : ℕ) (hI : 0 < I) (w : Order u F) (a : Script f l) :
    List (Family m n s (grade f) l) := w.seq.map fun p j => (a p j).run m hI

theorem timed (m : ℕ) (hI : 0 < I) (w : Order u F) (a : Script f l) :
    List.Forall₂ (Timed n s) (parts (ell n) u.chunk) (run m hI w a) := by
  rw [← w.cover,run]
  induction w.seq with
  | nil => exact .nil
  | cons p ps ih => exact .cons (fun j => (p.2.segment m (a p j).axis hI _).duration) ih

theorem independent (m : ℕ) (hI : 0 < I) (w : Order u F) (a : Script f l) (j : History l) :
    WindowData.independent ((run m hI w a).map (· j)) := by
  apply Live.independent
  rw [run,List.map_map,List.pairwise_map]
  exact w.order.imp fun {p t} h => (a p j).disjoint m hI (a t j) h

end
end ThinMatmul.LiveChart.Cut
