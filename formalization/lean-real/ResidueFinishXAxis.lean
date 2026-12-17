import ResidueFinishXNormal

/-! On an actual Fourier digit the row schedule is exactly finRange.
Every source occurs once. The numeric generator uses both ordinal
indices directly and the known prime power, without a comparison
function for an abstract factor type. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
namespace ThinMatmul.Layer
open IntegralAlgebra.Modular.Expr.Select (sources)
open SpareCopies
variable {M h w : ℕ} {I : Type}

open private unique from ThinMatmul.LayerShear

private theorem distinct_eq [DecidableEq I] (xs : List I) (ok : xs.Nodup) : unique xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp ok
    rw [unique,ite_eq_right a,ih b]

theorem range_sources (z : Slots h (Fin w)) (i : Fin (h+1)) :
    sources (Schedule.fin w) z i = (List.finRange w).map fun j => (i,j) := by
  simp only [sources,Layer.cross,List.map_map,Function.comp_def]
  change (unique (List.finRange w)).map (fun j => (i,j)) = _
  rw [distinct_eq _ (List.nodup_finRange _)]

end ThinMatmul.Layer

namespace ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
open SpareCopies Layer
variable {M h w : ℕ}

private theorem ordinal (i : Fin w) : (List.finRange w).idxOf i = i.val := by
  let j : Fin (List.finRange w).length := ⟨i.val,by simp⟩
  have e : (List.finRange w).get j = i := by rw [List.get_eq_getElem,List.getElem_finRange];rfl
  have a := List.get_idxOf (List.nodup_finRange w) j
  rw [e] at a
  exact a

def kernel (p : Part M) (back : Bool) (n h : ℕ) (i j : Fin p.size) : Expr M :=
  if 1 < p.size then cleared p back n h i j else ident M h

theorem kernel_eq (hm : 0 < M) (p : Part M) (back : Bool) (n h : ℕ) (i j : Fin p.size) :
    kernel p back n h i j = pick hm h p.size back n i.val j.val := by
  unfold kernel pick
  by_cases e : 1 < p.size
  · rw [ite_eq_left e,ite_eq_left e,chosen hm p e]
    simp only [i.isLt,j.isLt,and_self,↓reduceDIte]
  · rw [ite_eq_right e,ite_eq_right e]

def localRow (h k : ℕ) (dir : Bool) (p : Part M) (z : Slots h (Fin p.size)) :
    Wires M (Slots h (Fin p.size)) :=
  (z,ident M h) ::
    if dir then
      if left k z.1 then
        (List.finRange p.size).map fun j =>
          ((SpareCopies.next z.1,j),kernel p false (z.1.val+1) h z.2 j)
      else []
    else
      if right k z.1 then
        (List.finRange p.size).map fun j =>
          ((prev z.1,j),Expr.neg (kernel p true z.1.val h z.2 j))
      else []

theorem localRow_eq (hm : 0 < M) (h k : ℕ) (dir : Bool) (p : Part M) :
    localRow h k dir p = axis hm h k dir (Schedule.fin p.size) := by
  funext z
  simp only [localRow,axis,range_sources,List.map_map,Function.comp_def,kernel_eq hm,Schedule.size_fin]
  change _ = (z,ident M h) :: (if dir then _ else _)
  simp only [Schedule.fin,ordinal]

end ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
