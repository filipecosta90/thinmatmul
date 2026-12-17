import MeshFee

/-! A finite representation for each simultaneous algebra program. All
arrays consist of finite addresses and signed integers. Sequential scans
read the six port lists, including repetitions and unused ports. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5500
set_option cleanup.letToHave false
namespace ThinMatmul.Aspect.Mesh.Trace.Replay
open Scale IntegralAlgebra
open GroupedRect.Combine (Block blocks)
variable {m I x y k r P : ℕ} {T : Type} [DecidableEq T]

def locate (hr : 0 < r) (z : T) : List T → List (Fin r) → Fin r
  | t::ts, i::is => if t=z then i else locate hr z ts is
  | _,_ => ⟨0,hr⟩

theorem located (hr : 0 < r) (z : T) (l : List T) (f : T → Fin r) (extra : List (Fin r))
    (hz : z ∈ l) : locate hr z l (l.map f ++ extra) = f z := by
  induction l with
  | nil => exact False.elim (List.not_mem_nil hz)
  | cons a l ih =>
    rw [List.map_cons,List.cons_append,locate]
    split
    · subst a; rfl
    exact ih ((List.mem_cons.mp hz).resolve_left (by grind))

def readList (hr : 0 < r) (s : Schedule T) (a : List (Fin r)) :=
  (fun i => locate hr i s.entries a,a.drop s.size)

theorem readList_written (hr : 0 < r) (s : Schedule T) (f : T → Fin r) (extra : List (Fin r)) :
    readList hr s (s.entries.map f ++ extra) = (f,extra) := by
  refine Prod.ext (funext fun i => located hr i s.entries f extra (s.covers i)) ?_
  change (s.entries.map f ++ extra).drop s.entries.length = _
  simpa only [List.length_map] using
    (List.drop_append_length (l₁:=s.entries.map f) (l₂:=extra))

structure Connections (I x y k r : ℕ) where
  X : GroupedRect.Combine.Block I x y → Fin r
  Y : GroupedRect.Combine.Block I y k → Fin r
  Z : GroupedRect.Combine.Block I x k → Fin r
  port : Fin r → Fin r × Fin r × Fin r

def pins (I x y k : ℕ) (hr : 0 < r) (l : List (Fin r)) : Connections I x y k r :=
  let u := readList hr (blocks I x y) l
  let v := readList hr (blocks I y k) u.2
  let w := readList hr (blocks I x k) v.2
  let f := readList hr (Schedule.fin r) w.2
  let g := readList hr (Schedule.fin r) f.2
  let h := readList hr (Schedule.fin r) g.2
  ⟨u.1,v.1,w.1,fun i => (f.1 i,g.1 i,h.1 i)⟩

theorem pins_ok (hr : 0<r) (p : Connections I x y k r) :
    pins I x y k hr (assignments p.X p.Y p.Z p.port) = p := by
  have last (f : Fin r → Fin r) :
      readList hr (Schedule.fin r) ((List.finRange r).map f) = (f,[]) := by
    simpa [Schedule.fin] using readList_written hr (Schedule.fin r) f []
  have step (f : Fin r → Fin r) (l : List (Fin r)) :
      readList hr (Schedule.fin r) ((List.finRange r).map f ++ l) = (f,l) :=
    readList_written hr (Schedule.fin r) f l
  simp only [pins,assignments,List.append_assoc,readList_written,step,last]

def readRow (P : ℕ) (i : Fin r) (xs : List (Cell r m)) : Layer.Row (E m) (Fin r) P :=
  match xs.map fetch with
  | [] => Layer.Row.single i 0
  | x::l => if h : l.length ≤ P then ⟨x,l,h⟩ else Layer.Row.single i 0

theorem row_ok (i : Fin r) (w : Layer.Row (E m) (Fin r) P) :
    readRow P i (row w) = w := by
  unfold readRow
  rw [read_row]
  simp only [dite_eq_left w.fit]

def readStep (P : ℕ) (l : List (List (Cell r m))) : Layer.Step (E m) (Fin r) P :=
  fun i => readRow P i (l[i.val]?.getD [])

theorem step_ok (w : Layer.Step (E m) (Fin r) P) : readStep P (one w) = w := by
  funext i
  have seen : (List.finRange r)[i.val]? = some i := by
    rw [List.getElem?_eq_getElem (by simp)]
    simp
  simp only [readStep,one,List.getElem?_map,seen,Option.map_some,Option.getD_some,row_ok]

theorem steps_ok {hm : 0<m} (l : StepList hm (Fin r) P) :
    (written l).map (readStep P) = eraseSteps l := by
  simp only [written,List.map_map,Function.comp_def,step_ok]
  change (IntegralLayers.cleared l).map id = _
  rw [List.map_id]
  rfl

end ThinMatmul.Aspect.Mesh.Trace.Replay
