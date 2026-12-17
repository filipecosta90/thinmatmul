import Adaptive
import LiveRectangle
import LiveFrames

/-! A window is identified by its position in the chronological
block, including a final short window. Its digits form a factor of
the common block word. -/
namespace ThinMatmul.LiveChart
open PackedBranch (Job Dots Shapes Plan)
open Population (ell)
open LiveCap (Site Marked)
open ThinMatmul.Dyadic (level Pair)
open ReaderPolicy.DyadicBlock
open ReaderResidue (Shape)
open BlockVariance (blockMoves parts Tuple)
noncomputable section
variable {n d s I : ℕ} {V : Dots} {jobs : List Job} {F G : Shapes s} {q : Plan s jobs F G}
    {u : Site n d s jobs V} {ls : List ℕ}

structure Cut (u : Site n d s jobs V) (F : Shapes s) (ls : List ℕ) where
  pre : List ℕ
  post : List ℕ
  base : ℕ
  top : ℕ
  split : u.chunk = pre ++ ls ++ post
  ordered : ls = List.range' base ls.length
  extent : base + ls.length ≤ top
  size : ∀ i, (F i).x = 2^top
  member : ls ∈ parts (ell n) u.chunk

theorem sectionRange {lo : ℕ} {a b c : List ℕ}
    (e : a ++ b ++ c = List.range' lo (a ++ b ++ c).length) :
    b = List.range' (lo+a.length) b.length := by
  simp only [List.length_append,← List.range'_append,one_mul] at e
  have h := (List.append_inj e (by simp)).1
  exact (List.append_inj h (by simp)).2

theorem cut {z : Adaptive} (mark : Marked (Adaptive.cfg n z) u.chunk q)
    (mem : ls ∈ parts (ell n) u.chunk) : Nonempty (Cut u F ls) := by
  obtain ⟨k,eq,_,size,_⟩ := mark.policy
  obtain ⟨a,c,h⟩ := List.append_of_mem mem
  have e := (BlockVariance.parts_flat (Population.ell_pos n) u.chunk).symm
  rw [h,List.flatten_append,List.flatten_cons,← List.append_assoc] at e
  refine ⟨⟨a.flatten,c.flatten,k+a.flatten.length,k+u.chunk.length,e,
    sectionRange (c:=c.flatten) ?_,?_,size,mem⟩⟩
  · rw [e] at eq; exact eq
  rw [e,List.length_append,List.length_append]; omega

namespace Cut
variable (t : Cut u F ls)

include t in
theorem short : ls.length ≤ ell n :=
  BlockVariance.parts_short (Population.ell_pos _) _ _ t.member



def ps := entries t.base ls.length (show 4 ≤ n by have := u.hn; omega)
  (show 2^level n ≤ n from (Population.mesh_size (by have := u.hn; omega)).2.1)
  t.short (List.replicate s ⟨0,ReaderResidue.stride_pos _ _⟩)

theorem length : t.ps.length = s := by simp [ps,entries]

def D (u : Site n d s jobs V) (ls : List ℕ) := Dual.alphabet (level n) ls.reverse
  (show 2^level n ≤ n from (Population.mesh_size (by have := u.hn; omega)).2.1)

def rest := blockMoves s (level n) (t.pre ++ t.post)

theorem perm :
    (t.rest ++ bundle (D (u:=u) (ls:=ls)) t.ps).Perm u.word := by
  have eq : bundle (D (u:=u) (ls:=ls)) t.ps =
      BlockVariance.Reader.moves (Dual.make (IntegralAlgebra.E 1) (level n) ls.reverse
        (show 2 ≤ n by have := u.hn; omega)
        (show 2^level n ≤ n from (Population.mesh_size (by have := u.hn; omega)).2.1) t.ps) := by
    generalize t.ps = xs
    induction xs with
    | nil => rfl
    | cons p xs ih =>
      exact congrArg (fun l => (D (u:=u) (ls:=ls)).moves ++ l) ih
  rw [eq]
  have h := LiveCap.ordered (IntegralAlgebra.E 1) (level n) ls.reverse
    (show 2 ≤ n by have := u.hn; omega)
    (show 2^level n ≤ n from (Population.mesh_size (by have := u.hn; omega)).2.1) t.ps
  rw [t.length] at h
  apply (List.Perm.append_left _ (h.trans (LiveCap.reverse_moves s n ls))).trans
  rw [Site.word,t.split]
  simp only [rest,blockMoves,List.flatMap_append,List.append_assoc]
  exact List.Perm.append_left _ List.perm_append_comm

end Cut
end
end ThinMatmul.LiveChart
