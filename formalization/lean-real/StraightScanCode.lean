import StraightPacketCode

namespace ThinMatmul.Straight.Add
open ScanCircuit PacketRecovery ScanCost CyclicScans WeightedRows
variable {I J O A : Type} [DecidableEq I]
theorem collect_at (F : I → Add J O) (l : List I) (x : Input J) (i : I) (o : O) :
    (collect F l).eval x (i,o) = lookup i (fun _ => 0) (l.map (fun k => (k,(F k).eval x))) o := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [collect,select_eval,pair_eval,List.map_cons,lookup]
    by_cases e : i = j
    · subst i; simp
    simp [e,Ne.symm e,ih]

variable [DecidableEq J] (N : Transpose.Network Int J I) (mark : I → Bool) (d : Nat)
abbrev KeyPair (I J : Type) := List I × List J

def feedKey (k : KeyPair I J) (i : J) : KeyPair I J := (k.1,i::k.2)
def advance (n : Nat) : Add (KeyPair I J) (KeyPair I J) :=
  let P := fun k => (Emit.lower N).route (feedKey k) id
  (collect P (ScanCircuit.keys N mark 1 8 d n)).trim fun p =>
    (p.1.getLast?).map (fun i => ((p.1.dropLast,p.2),i))

def scanLayers : Nat → Add (List J) (KeyPair I J)
  | 0 => send Prod.snd
  | n+1 => (scanLayers n).seq (advance N mark d n)

variable (plain : IntegerGates.Plain N.gates)
include plain in
theorem layers_size (n : Nat) :
    (scanLayers N mark d n).gates.length ≤
      ((List.range n).map fun j => (ScanCircuit.keys N mark 1 8 d j).length * N.cost).sum := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [scanLayers,seq_size,List.range_succ,List.map_append,List.sum_append,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,advance,trim_size]
    exact Nat.add_le_add ih (collect_size _ _ _ fun _ _ => by
      rw [route_size,(Emit.lower_spec N plain).1];exact Nat.le_refl _)

include plain in
theorem layers_eval (n : Nat) (x : Input (List J)) (p : List I) (s : List J) :
    (scanLayers N mark d n).eval x (p,s) = layer N mark 1 8 d x n p s := by
  induction n generalizing p s with
  | zero => rfl
  | succ n ih =>
    have e (k : KeyPair I J) :
        ((Emit.lower N).route (feedKey k) id).eval ((scanLayers N mark d n).eval x) =
          N.eval (fun c => layer N mark 1 8 d x n k.1 (c::k.2)) := by
      funext i
      rw [route_eval,(Emit.lower_spec N plain).2]
      have h : (scanLayers N mark d n).eval x ∘ feedKey k =
          (fun c => layer N mark 1 8 d x n k.1 (c::k.2)) := funext (fun _ => ih ..)
      rw [h];rfl
    simp only [scanLayers,seq_eval,advance,trim_eval,layer,ScanCircuit.next]
    cases p.getLast? with
    | none => rfl
    | some i =>
      simp only [Option.map_some,Option.getD_some,collect_at,e]

def startCode (i : Nat) := (scanLayers N mark d d).route (turn (d-i)) (fun w => (turn i w,[]))

include plain in
theorem startCode_spec (i : Nat) :
    (startCode N mark d i).gates.length ≤ costStart N mark 1 8 d ∧
      ∀ x w, (startCode N mark d i).eval x w = runStart N mark 1 8 d x i w := by
  refine ⟨by rw [startCode,route_size];exact layers_size N mark d plain d,?_⟩
  intro x w
  rw [startCode,route_eval,layers_eval N mark d plain]
  rfl

end ThinMatmul.Straight.Add
