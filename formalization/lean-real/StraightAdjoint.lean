import StraightRecord
import StraightReverse
import ThinMatmul.BatchRestrictionCells

/-! A search-free transpose. The two writes per forward gate reverse
to two accumulations. Gathering the old outputs costs one gate each. -/
namespace ThinMatmul.Straight.Record
open Transpose (Network scatter)
open IntegerGates (Plain)
variable {I O : Type} {n j : Nat}

def bank (s : Schedule I) (n : Nat) := Panel.options (s.either (Schedule.fin n))

theorem distinct (s : Schedule I) (hs : s.entries.Nodup) (n : Nat) :
    (bank s n).entries.Nodup := by
  have h := Dense.distinct_sum s (Schedule.fin n) hs (List.nodup_finRange _)
  simpa [bank,Panel.options,List.Nodup,List.pairwise_map] using h

theorem pair_size (gs : List (Gate I)) (j : Nat) :
    ((record n j gs).map Transpose.Gate.cost).sum = 2*gs.length := by
  induction gs generalizing j with
  | nil => rfl
  | cons g gs ih =>
    rcases g with ⟨_|_,i,k⟩ <;> simp [record,writePair,Transpose.Gate.cost,ih] <;> omega

theorem plain (gs : List (Gate I)) (j : Nat) :
    Plain (record n j gs) := by
  induction gs generalizing j with
  | nil => intro c i; simp [record]
  | cons g gs ih =>
    intro c i
    rcases g with ⟨_|_,v,w⟩ <;> simp [record,writePair,ih (j+1) c i]

variable [DecidableEq I] (s : Schedule I) (t : Schedule O)
  (hs : s.entries.Nodup) (ht : t.entries.Nodup) (P : Add I O)
def network : Network Int I O where
  Reg := Reg I P.gates.length
  eqReg := inferInstance
  regs := bank s P.gates.length
  distinct := distinct s hs _
  inputs := s
  outputs := t
  inDistinct := hs
  outDistinct := ht
  input i := some (.inl i)
  output o := addr P.gates.length P.gates.length (P.out o)
  gates := record P.gates.length 0 P.gates

include hs in
theorem start (x : Input I) :
    scatter (fun a => (some (.inl a) : Reg I n)) x s.entries = view x [] := by
  funext z
  rw [Panel.scatter_sum]
  rcases z with _ | (i|k)
  · simp [view,Panel.total_zero]
  · simp only [Option.some.injEq,Sum.inl.injEq,view]
    exact BatchRestriction.select _ hs i (s.covers i) x
  · simp [view,Panel.total_zero]

theorem network_eval : (network s t hs ht P).eval = P.eval := by
  funext x o
  let n := P.gates.length
  change (record n 0 P.gates).foldl Transpose.Gate.run
    (scatter (fun i => some (.inl i)) x s.entries) (addr n n (P.out o)) = _
  have e := record_eval (n:=n) x [] P.gates (by simp [n])
  simp only [List.length_nil] at e
  rw [start s hs x,e]
  have len : (P.gates.foldl (step x) []).length = n := by simp [step_length,n]
  exact (congrArg (fun i => view x (P.gates.foldl (step x) [])
    (addr n i (P.out o))) len.symm).trans (at_addr x _ (Nat.le_of_eq len) _)

def reverse := Emit.lower (network s t hs ht P).transpose

theorem reverse_spec :
    (reverse s t hs ht P).gates.length = t.size + 2*P.gates.length ∧
    (reverse s t hs ht P).eval = adjoint t.entries P.eval := by
  let Q := network s t hs ht P
  have pl : Plain Q.transpose.gates := by
    intro c i hi
    obtain ⟨g,hg,e⟩ := List.mem_map.mp hi
    have pr : Plain Q.gates := plain _ _
    have me := List.mem_reverse.mp hg
    cases g <;> simp [Transpose.Gate.transpose] at e
    rcases e with ⟨rfl,rfl⟩
    exact pr _ _ me
  obtain ⟨size,run⟩ := Emit.lower_spec Q.transpose pl
  refine ⟨size.trans ?_,run.trans ?_⟩
  · have b : Q.cost = s.size + 2*P.gates.length := congrArg (s.size+·) (pair_size _ _)
    have e := Q.cost_transpose
    change Q.transpose.cost + s.size = Q.cost + t.size at e
    omega
  · funext x i
    rw [Q.transpose_apply i x,show Q.eval = P.eval from network_eval s t hs ht P]
    rfl

end ThinMatmul.Straight.Record
