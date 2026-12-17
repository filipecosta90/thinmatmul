import Adaptive
import LiveShell

/-! The rectangular array over one window, ordered by root index.
The serial labels, both shared indices and the monomial index in
each column are exactly those of the physical residue chart. -/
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

def ShapeBounds (ps : List (Shape n)) (U L : ℕ) :=
  ∀ p ∈ ps, p.v = U ∧ p.w = U ∧ p.L = L

abbrev WindowCell (D : Digits n m) (U L : ℕ) :=
  Tuple D.moves × Fin U × Fin U × Fin L

def peelIndex (α : Type) (r : ℕ) : (Fin (r+1) → α) ≃ α × (Fin r → α) :=
  ⟨fun f => (f 0,fun i => f i.succ),fun x => Fin.cases x.1 x.2,
    fun f => funext fun i => by cases i using Fin.cases <;> simp,fun x => by simp⟩

def shapeRows (D : Digits n m) :
    (ps : List (Shape n)) → ShapeBounds ps U L →
      (Fin ps.length → WindowCell D U L) ≃ Physical D.Labels ps
  | [], _ => ⟨fun _ => (),fun _ i => Fin.elim0 i,
      fun _ => funext fun i => Fin.elim0 i,fun _ => rfl⟩
  | p::ps, h =>
    let e := h p List.mem_cons_self
    let first := (labels D).symm.prodCongr
       ((finCongr e.1.symm).prodCongr
         ((finCongr e.2.1.symm).prodCongr (finCongr e.2.2.symm)))
    (peelIndex _ ps.length).trans
      (first.prodCongr (shapeRows D ps (fun i hi => h i (List.mem_cons_of_mem _ hi))))

theorem box_shapeRows (D : Digits n m) (ps : List (Shape n)) (h : ShapeBounds ps U L)
    (x : Fin ps.length → WindowCell D U L) :
    (box D ps (shapeRows D ps h x)).1 = rowsOf D ps (fun i => (x i).1) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    let t : ShapeBounds ps U L := fun i hi => h i (List.mem_cons_of_mem _ hi)
    change combine D.moves (bundle D ps)
      (labels D ((labels D).symm (x 0).1),
        (box D ps (shapeRows D ps t (fun i => x i.succ))).1) = _
    rw [Equiv.apply_symm_apply,ih]
    rfl

def readCell (D : Digits n m) :
    (ps : List (Shape n)) → Physical D.Labels ps → Fin ps.length →
      D.Labels × ℕ × ℕ × ℕ
  | [],_,i => Fin.elim0 i
  | _::ps,x,i => Fin.cases
      (x.1.1,x.1.2.1.val,x.1.2.2.1.val,x.1.2.2.2.val)
      (fun j => readCell D ps x.2 j) i

theorem read_shapeRows (D : Digits n m) (ps : List (Shape n)) (h : ShapeBounds ps U L)
    (x : Fin ps.length → WindowCell D U L) (i : Fin ps.length) :
    readCell D ps (shapeRows D ps h x) i =
      ((labels D).symm (x i).1,(x i).2.1.val,(x i).2.2.1.val,(x i).2.2.2.val) := by
  induction ps with
  | nil => exact Fin.elim0 i
  | cons p ps ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact ih (fun i hi => h i (List.mem_cons_of_mem _ hi)) (fun k => x k.succ) j

namespace Cut
variable (t : Cut u F ls)
theorem row_sizes : ShapeBounds t.ps (n^92) (2^(t.base + ls.length)) := by
  intro p hp
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
  exact ⟨rfl,rfl,rfl⟩
end Cut

end
end ThinMatmul.LiveChart
