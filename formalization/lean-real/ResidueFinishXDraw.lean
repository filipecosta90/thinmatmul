import ResidueFinishXChildren

/-! Construct every connecting wire in a column from two tables at
the boundary. Split the right subcolumn recursively. Its output supplies
both input and output addresses for the subsequent left issue. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7800
namespace ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
open Initial.Replay (Decisions)
open Initial.Replay.GradeMeter (dims formIssue)
open Population (ell)
open ColumnX (Good volume Address port layoutOf ordered padded sendLeft sendRight rows)
open SingleRun.Spare (reserved)
open SpareCopies (coords)
variable {M n d b v N : ℕ} {hm : 0 < M} {B U : Type}

open Initial.Replay (duplicate)
open ColumnX (stageOf)

abbrev Cables (N : ℕ) := (Fin N → Option (Fin N)) × (Fin N → Option (Fin N))

def fetch (s : List ℕ) (i : Point n d b v) :=
  s[addr (reserved n d) v i.1.val i.2.1.val i.2.2.val]?.getD 0

def emit (n d N b : ℕ) (l s t : List ℕ) : Cables N :=
  wireFile n d N b l.prod l (fetch s) (fetch t)

def draw (n d N : ℕ) : List (List ℕ) → ℕ → List ℕ → List ℕ → List (Cables N)
  | [], b, s, t => [emit n d N b [] s t]
  | l::ls, b, s, t =>
    let x := l.prod
    let y := ls.flatten.prod
    let right := fun w => flat n d (b*x) y (readRight x y w)
    let left := flat n d (b*y) x (readLeft x y t)
    draw n d N ls (b*x) (right s) (right t) ++ [emit n d N (b*y) l left left]

abbrev Tape (hm : 0 < M) (n N : ℕ) := StepList hm (Fin N) (Initial.width n)

def Explicit (hm : 0 < M) (n d : ℕ) (f : Summary) (w : Cables N) (fs : Tape hm n N) :=
  ∃ core : Tape hm n N, fs = [Graded.wireFactor hm _ w.1] ++ core ++
      [Graded.wireFactor hm _ w.2] ∧ buildShort hm n d f = exposed core f.occupied ∧
    Holes core f.occupied ∧ f.occupied ≤ N

inductive Correspond (hm : 0 < M) (n d : ℕ) :
    List Summary → List (Cables N) → Tape hm n N → Prop where
  | one {f : Summary} {w : Cables N} {fs : Tape hm n N} (ok : Explicit hm n d f w fs) :
    Correspond hm n d [f] [w] fs
  | join {a b : List Summary} {x y : List (Cables N)} {u v : Tape hm n N}
      (p : Correspond hm n d a x u) (q : Correspond hm n d b y v) :
    Correspond hm n d (a++b) (x++y) (u++v)

private theorem vacant {P : ℕ} (gs : StepList hm (Fin N) P) :
    exposed gs 0 = (List.replicate gs.length [],[]) := by
  simp [exposed,expected,IntegralLayers.cleared,Function.comp_def,List.map_const']

theorem emit_issue (l : Axes hm) (a : Decisions l) (hn : 513 ≤ n)
    (q : Good n l) (fit : l.length ≤ d*ell n^2) (e : B ≃ Fin b)
    (src dst : Address l B n d ↪ Fin N) (enough : b*padded n d*volume l ≤ N) :
    Correspond hm n d [formIssue l n d b]
      [emit n d N b (dims l) (listLabels l a q e src) (listLabels l a q e dst)]
      (ColumnX.issue l a hn q fit e src dst enough).fs := by
  have hit (f : Address l B n d ↪ Fin N) :
      fetch (n:=n) (d:=d) (b:=b) (v:=volume l) (listLabels l a q e f) = labels l a q e f :=
    funext (flat_at _)
  have same : emit n d N b (dims l) (listLabels l a q e src) (listLabels l a q e dst) =
      wireFile n d N b (volume l) (dims l) (labels l a q e src) (labels l a q e dst) :=
    congrArg₂ (wireFile n d N b (volume l) (dims l)) (hit src) (hit dst)
  rw [same]
  let core := (Initial.Replay.place (layoutOf l a hn fit enough)
    (duplicate b (duplicate (ColumnX.suffix l n d) (stageOf l a q)))).fs
  obtain ⟨entry,off,room⟩ := short_placed l a hn q fit enough
  refine .one ⟨core,wired_issue l a hn q fit e src dst enough,?_,off,room⟩
  unfold buildShort
  split
  · rename_i z
    rw [z,vacant]
    have v := List.Forall₂.length_eq (columns_emit l a q)
    rw [columns,program_length,IntegralLayers.cleared,List.length_map] at v
    have len : (formIssue l n d b).dims.length = l.length := List.length_map _
    simp only [core,Initial.Replay.place,duplicate,Parallel.repeatSteps,List.length_map,len,v]
  · exact entry

end ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
