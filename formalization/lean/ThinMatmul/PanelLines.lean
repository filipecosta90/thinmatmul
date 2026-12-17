import ThinMatmul.PanelScans

/-!
# Addressing arrays in a scan

Input arrays are numbered by their positions in the schedule. Output
reads may use any scheduled label. A direct key reads its input digit
word, bypassing the marginal circuit.
-/

namespace ThinMatmul.Panel
open ThinMatmul.DisjointRecovery Lean.Grind
universe u
variable {D I : Type} {d L : Nat} {K : Type u} [CommRing K]
  [DecidableEq D] {alpha : Schedule D} [DecidableEq I]
  (l : List I) (S : Scanner alpha d l.length K)

def number (l : List I) (i : I) (h : i ∈ l) : Fin l.length :=
  ⟨l.idxOf i,List.idxOf_lt_length_of_mem h⟩

theorem get_number (i : I) (h : i ∈ l) : l.get (number l i h) = i :=
  List.getElem_idxOf _

def forwardLines (z : D) (X : I → Word d D → K) :=
  let T := S.forward (fun j => X (l.get j))
  fun i k => if h : i ∈ l then
    if k ∈ extra alpha d then T (number l i h) k
    else X i (fun a => (k a).getD z)
    else 0

def backwardLines (Y : I → Key d D → K) :=
  let T := S.backward (fun j => Y (l.get j))
  fun i x => if h : i ∈ l then T (number l i h) x else 0

theorem forwardLines_eq (nd : alpha.entries.Nodup) (ok : S.Valid L)
    (z : D) (X : I → Word d D → K) (i : I) (hi : i ∈ l) (k : Key d D)
    (hk : k ∈ storage alpha d) :
    forwardLines l S z X i k = marginal (indices alpha d) (X i) k := by
  unfold forwardLines
  rw [dite_eq_left hi]
  split
  · next e => rw [ok.2.2.1 _ _ _ e, get_number]
  · next e =>
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ((List.mem_append.mp hk).resolve_right e)
    exact all_fixed alpha nd z (X i) _ ⟨x,rfl⟩

theorem backwardLines_eq (ok : S.Valid L)
    (Y : I → Key d D → K) (i : I) (hi : i ∈ l) (x : Word d D) :
    backwardLines l S Y i x = dual alpha (Y i) x := by
  unfold backwardLines
  rw [dite_eq_left hi, ok.2.2.2, get_number]

end ThinMatmul.Panel
