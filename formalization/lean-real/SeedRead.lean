import SeedCut

/-! Score conversion leaves every test and every linear coefficient unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
namespace ThinMatmul.LiveChart.Cut
open PackedBranch IntegralAlgebra
open VectorBranch (On Selected)
open ChainRows.Prefix.Machine
open ReaderPolicy WindowPower
open LiveCap (Site)
open PackedHistory (History Batch)
variable {n d s I : ℕ}
    {V : Dots} {jobs : List Job} {F : Shapes s}
    {u : Site n d s jobs V} {ls : List ℕ}
    {f : Layout u I F} {l : List Batch}
    (m : ℕ) (hI : 0 < I) (a : Script f l) (j : History l)

theorem allow (ps : List (Piece u F)) (i : First I u.kept F) :
    WindowData.allowed (ps.map fun p => Space.realWindow (execute m hI (a p j))) i ↔
    WindowData.allowed (ps.map fun p => (a p j).run m hI) i := by
  unfold WindowData.allowed
  constructor <;> intro h w hw <;> obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hw <;>
    exact h _ (List.mem_map_of_mem hp)

theorem separate (ps : List (Piece u F)) :
    WindowData.independent (ps.map fun p => Space.realWindow (execute m hI (a p j))) ↔
    WindowData.independent (ps.map fun p => (a p j).run m hI) := by
  induction ps with
  | nil => exact Iff.rfl
  | cons p ps ih =>
    rw [List.map_cons,List.map_cons,WindowData.independent,WindowData.independent]
    simp only [ih,allow]
    exact Iff.rfl

theorem total (ps : List (Piece u F)) :
    WindowData.totalMap (ps.map fun p => Space.realWindow (execute m hI (a p j))) =
    WindowData.totalMap (ps.map fun p => (a p j).run m hI) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons,List.map_cons,WindowData.totalMap,WindowData.totalMap,ih]
    rfl

end ThinMatmul.LiveChart.Cut
