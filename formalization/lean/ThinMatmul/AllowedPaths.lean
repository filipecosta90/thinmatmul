import ThinMatmul.PathBatch
import ThinMatmul.BoundedBank

/-! The tensor power and the expansion only introduce the scalars
from the chosen paths. The transposed decoder introduces none. -/
namespace ThinMatmul.PathBatch
open Transpose GroupedRect BoundedBank
universe w
variable {K : Type w} {I O : Type} {r s : Nat} {ok : K → Prop}

theorem trans_allowed (C : Network K I O) (h : Allowed ok C.gates) :
    Allowed ok C.transpose.gates := by
  intro c i hi
  obtain ⟨g,hg,eq⟩ := List.mem_map.mp hi
  have mem := List.mem_reverse.mp hg
  cases g <;> simp [Gate.transpose] at eq
  obtain ⟨rfl,rfl⟩ := eq
  exact h _ _ mem

theorem allowed (C : Network K I (Fin r)) (D : Network K (Fin r) O)
    (p : Fin s → Fin r) (c : Fin s → K)
    (hc : Allowed ok C.gates) (hd : Allowed ok D.gates) (limit : ∀ j, ok (c j)) :
    Allowed ok (right C p c).gates ∧ Allowed ok (decode D p).gates := by
  constructor
  · refine BoundedBank.link (Bank.ports C (Schedule.fin s) (List.nodup_finRange _) p)
        (diagonal c) hc ?_
    intro k i hi
    obtain ⟨j,_,h⟩ := List.mem_map.mp hi
    cases h
    exact limit i
  · exact trans_allowed (Bank.ports D.transpose (Schedule.fin s)
      (List.nodup_finRange _) p) (trans_allowed D hd)

end ThinMatmul.PathBatch
