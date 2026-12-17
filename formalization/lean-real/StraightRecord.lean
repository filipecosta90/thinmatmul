import StraightEmit
import ThinMatmul.PanelFastRead
import ThinMatmul.PanelCost
import ThinMatmul.DenseNetwork

/-! Record each signed gate as a pair of writes to a fresh register.
References to future gates must still read zero. -/
namespace ThinMatmul.Straight.Record
open Transpose (put scatter Network)
variable {I O : Type} {n j : Nat}

abbrev Reg (I : Type) (n : Nat) := Option (I ⊕ Fin n)
def slot (n j : Nat) : Reg I n :=
  if h : j < n then some (.inr ⟨j,h⟩) else none

def addr (n j : Nat) : Wire I → Reg I n
  | none => none
  | some (.inl i) => some (.inl i)
  | some (.inr k) => if k < j then slot n k else none

def view (x : Input I) (l : List Int) : Reg I n → Int
  | none => 0
  | some (.inl i) => x i
  | some (.inr k) => l[k.val]?.getD 0

theorem at_addr (x : Input I) (l : List Int) (h : l.length ≤ n) (i : Wire I) :
    view x l (addr n l.length i) = read x l i := by
  rcases i with _|(_|k)
  · rfl
  · rfl
  by_cases m : k < l.length
  · simp [addr,m,slot,Nat.lt_of_lt_of_le m h,view,read]
  · simp [addr,m,view,read]

theorem fresh (h : j < n) (i : Wire I) : addr n j i ≠ (slot n j : Reg I n) := by
  rcases i with _|(_|k) <;> simp [addr,slot,h]
  omega

variable [DecidableEq I]

theorem view_push (x : Input I) (l : List Int) (h : l.length < n) (v : Int) :
    view (n:=n) x (l ++ [v]) = put (view x l) (slot n l.length) v := by
  funext w
  rcases w with _|(_|k)
  · simp [put,slot,h,view]
  · simp [put,slot,h,view]
  by_cases e : k.val = l.length
  · simp [put,slot,h,view,Fin.ext_iff,e]
  · simp only [put,slot,dite_eq_left h,view,Option.some.injEq,Sum.inr.injEq,Fin.ext_iff,
      ite_eq_right e]
    by_cases m : k.val < l.length
    · rw [List.getElem?_append_left m]
    · rw [List.getElem?_eq_none (by simp;omega : (l++[v]).length ≤ k.val),
        List.getElem?_eq_none (by omega : l.length ≤ k.val)]

def writePair (n j : Nat) (g : Gate I) : List (Transpose.Gate Int (Reg I n)) :=
  [.add (slot n j) (addr n j g.2.1),
    if g.1 then .sub (slot n j) (addr n j g.2.2) else .add (slot n j) (addr n j g.2.2)]

theorem pair_eval (x : Input I) (l : List Int) (h : l.length < n) (g : Gate I) :
    (writePair n l.length g).foldl Transpose.Gate.run (view x l) = view x (step x l g) := by
  have zero : view x l (slot n l.length) = 0 := by simp [view,slot,h]
  rw [step,view_push x l h]
  funext w
  by_cases e : w = slot n l.length
  · subst w
    rcases g with ⟨_|_,i,k⟩ <;>
      simp [writePair,Transpose.Gate.run,put,fresh h,zero,at_addr x l (Nat.le_of_lt h)]
  · rcases g with ⟨_|_,i,k⟩ <;> simp [writePair,Transpose.Gate.run,put,e]

def record (n : Nat) : Nat → List (Gate I) → List (Transpose.Gate Int (Reg I n))
  | _, [] => []
  | j, g::gs => writePair n j g ++ record n (j+1) gs

theorem record_eval (x : Input I) (l : List Int) (gs : List (Gate I)) (h : l.length+gs.length ≤ n) :
    (record n l.length gs).foldl Transpose.Gate.run (view x l) =
    view x (gs.foldl (step x) l) := by
  induction gs generalizing l with
  | nil => rfl
  | cons g gs ih =>
    rw [List.length_cons] at h
    rw [record,List.foldl_append,pair_eval x l (by omega),List.foldl_cons]
    have e : (step x l g).length = l.length+1 := by simp [step]
    rw [← e]
    exact ih _ (by rw [e];omega)

end ThinMatmul.Straight.Record
