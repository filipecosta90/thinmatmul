import TiltDirectCalls
import TiltDirectTensor

/-! Generate scale handles by a sequential walk of the row tables.
Only non-register data travels through the power compiler. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6300
set_option cleanup.letToHave false
namespace ThinMatmul.BudgetTransfer.Flat.Direct
open Lean.Grind Transpose GroupedRect
open BoundedBank (Allowed)
open Layer IntegralAlgebra RawPort.Vector
variable {m s P : ℕ}

def row (r : Row (Coeff m) (Fin s) P) :=
  (r.main :: r.extra).map Prod.snd

def layers (fs : Code m s P) : List (Coeff m) :=
  fs.flatMap fun t => t.entries.flatMap (row (m:=m))

theorem entries {A : Type} (t : Table s A) :
    (List.finRange s).map t.read = t.entries := by
  apply List.ext_getElem
  · rw [List.length_map,List.length_finRange,t.len]
  intro i _ _
  rw [List.getElem_map,List.getElem_finRange]
  rfl

theorem handle (t : Table s (Row (Coeff m) (Fin s) P)) (b : Bool) (i : Fin s) :
    scalars (recordRow (m:=m) b t i) =
      (row (m:=m) (t.read i)).map (unpack (m:=m)) := by
  simp only [scalars,coeff,recordRow,row,List.filterMap_cons,List.filterMap_flatMap,
    List.filterMap_nil,List.map_map]
  rw [List.map_eq_flatMap]
  rfl

theorem one (t : Table s (Row (Coeff m) (Fin s) P)) (b : Bool) :
    scalars ((List.finRange s).flatMap (recordRow (m:=m) b t)) =
      (t.entries.flatMap (row (m:=m))).map (unpack (m:=m)) := by
  rw [← entries t,List.flatMap_map,List.map_flatMap]
  simp only [scalars,List.filterMap_flatMap]
  exact congrArg (fun f => (List.finRange s).flatMap f) (funext (handle (m:=m) t b))

theorem rows_list (fs : Code m s P) (b : Bool) :
    scalars (rows (m:=m) b fs).1 = (layers (m:=m) fs).map (unpack (m:=m)) := by
  induction fs generalizing b with
  | nil => rfl
  | cons f l ih =>
    simp only [rows,cat,one (m:=m),ih]
    simp only [layers,List.flatMap_cons,List.map_append]

theorem sparse (fs : Code m s P) :
    scalars (Sparse.code (Schedule.fin s) false (Flat.read (m:=m) fs)) =
      (layers (m:=m) fs).map (unpack (m:=m)) :=
  Eq.trans (congrArg scalars (rows_ok (m:=m) false fs).1.symm) (rows_list fs false)

end ThinMatmul.BudgetTransfer.Flat.Direct
