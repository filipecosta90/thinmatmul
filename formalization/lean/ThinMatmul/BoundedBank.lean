import ThinMatmul.GroupedRectBankMany

/-! A register bank in which every scalar belongs to a specified set. -/
namespace ThinMatmul.BoundedBank
open Lean.Grind Transpose ScanCircuit GroupedRect
universe w v
variable {K : Type w} {R : Type}

def Allowed (ok : K → Prop) (gs : List (Gate K R)) :=
  ∀ c i, Gate.scale c i ∈ gs → ok c

variable {ok : K → Prop} {I J O S : Type}

theorem moved (l : List (Gate K R)) (f : R → S) (h : Allowed ok l) :
    Allowed ok (l.map (Link.move f)) := by
  intro c i hi
  obtain ⟨g,hg,eq⟩ := List.mem_map.mp hi
  cases g <;> simp [Link.move] at eq
  obtain ⟨rfl,rfl⟩ := eq
  exact h _ _ hg

theorem link (C : Network K I J) (D : Network K J O)
    (hc : Allowed ok C.gates) (hd : Allowed ok D.gates) :
    Allowed ok (Link.link C D).gates := by
  intro c i hi
  rcases List.mem_append.mp hi with h|h
  · rcases List.mem_append.mp h with g|g
    · exact moved _ _ hc _ _ g
    · obtain ⟨j,_,eq⟩ := List.mem_map.mp g
      contradiction
  · exact moved _ _ hd _ _ h

end ThinMatmul.BoundedBank
