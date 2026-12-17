import ResidueFinishXShort

/-! Placement into a larger physical array. Header and source ordinals
describe precisely the occupied prefix. Every other cleared row has one
zero entry on the diagonal. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7500
namespace ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
open BudgetTransfer.AlgebraDots (coordinates)
open IntegralLayers (Factor coeffs)
open Layer (Layout)
variable {M P N : ℕ} {hm : 0 < M} {S : Type}

def exposed (gs : StepList hm (Fin N) P) (z : ℕ) :=
  let rs := (List.finRange N).take z
  ((IntegralLayers.cleared gs).map (fun g => rs.map fun s => (edges (g s)).length),
   (expected gs rs).map fun u => (u.1.val,coordinates (tower M).D u.2))

def Holes (gs : StepList hm (Fin N) P) (z : ℕ) :=
  ∀ g ∈ IntegralLayers.cleared gs, ∀ i : Fin N, z ≤ i.val → edges (g i) = [(i,0)]

theorem image [DecidableEq S] (s : Schedule S) (nd : s.entries.Nodup) (sz : s.size ≤ N) :
    s.entries.map (Layout.ofSchedule s sz).put = (List.finRange N).take s.size := by
  apply List.ext_getElem
  · simp only [List.length_map,List.length_take,List.length_finRange,min_eq_left sz]
    rfl
  intro i hi he
  rw [List.getElem_map,List.getElem_take,List.getElem_finRange]
  exact Fin.ext (List.get_idxOf nd ⟨i,by simpa using hi⟩)

theorem exposed_eq [DecidableEq S] (s : Schedule S) (nd : s.entries.Nodup) (sz : s.size ≤ N)
    (gs : StepList hm S P) :
    exposed (gs.map (Graded.embedStep (Layout.ofSchedule s sz))) s.size =
      oracle gs s.entries := by
  let p := Layout.ofSchedule s sz
  dsimp only [exposed]
  rw [← image s nd sz]
  change ((IntegralLayers.cleared (gs.map (Graded.embedStep p))).map
      (fun g => (s.entries.map p.put).map fun j => (edges (g j)).length),
      (expected (gs.map (Graded.embedStep p)) (s.entries.map p.put)).map
        fun u => (u.1.val,coordinates (tower M).D u.2)) = _
  simp only [oracle,expected,IntegralLayers.cleared,List.map_map,List.map_flatMap,List.flatMap_map,
    Function.comp_def,Factor.cleared,Graded.embedStep,p.read,edges,coeffs,Layer.Row.map,
    List.map_cons,List.length_cons,List.length_map]
  rfl

theorem holes [DecidableEq S] (s : Schedule S) (sz : s.size ≤ N)
    (gs : StepList hm S P) :
    Holes (gs.map (Graded.embedStep (Layout.ofSchedule s sz))) s.size := by
  intro g hg i hi
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp hf
  have e : (Layout.ofSchedule s sz).get i = none := by
    simp only [Layout.ofSchedule,Layout.find,List.getElem?_eq_none hi,Option.bind_none]
  simp only [Factor.cleared,Graded.embedStep,e]
  rfl

variable {n b d : ℕ} {B : Type}
open Initial.Replay (Decisions duplicate)
open Initial.Replay.GradeMeter (formIssue)
open Population (ell)

theorem occupied (l : Axes hm) (n d b : ℕ) :
    (formIssue l n d b).occupied = (ColumnX.slots l n d b).size :=
  Initial.Replay.GradeMeter.length_eq _ _ _ _ _

theorem short_placed (l : Axes hm) (a : Decisions l) (hn : 513 ≤ n) (q : ColumnX.Good n l)
    (fit : l.length ≤ d*ell n^2) (enough : b * ColumnX.padded n d * ColumnX.volume l ≤ N) :
    let f := formIssue l n d b
    let x := Initial.Replay.place (ColumnX.layoutOf l a hn fit enough)
      (duplicate b (duplicate (ColumnX.suffix l n d) (ColumnX.stageOf l a q)))
    short hm n d f = exposed x.fs f.occupied ∧ Holes x.fs f.occupied ∧ f.occupied ≤ N := by
  let _inst := a.cellsEq (Initial.radius n + 1)
  dsimp only
  rw [short_eq l a q,occupied]
  have size := (ColumnX.slots_size l hn fit b).trans enough
  exact ⟨(exposed_eq _ (ColumnX.slots_nd l q d b) size _).symm,holes _ size _,size⟩
end ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
