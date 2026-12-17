import RawEncoderCombine
import RawRepairRun

/-! Graph rows are supplied in list order. The compiler consumes each
row once, and the final selector compares at most one row number at
each level. It uses no graph oracle or unmetered output function. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
namespace ThinMatmul.RawPort.Repair.Encoder
open PacketRecovery RecursivePacket RecursivePacket.Compile
variable {I J O P R : Type} {s t p q k L M : ℕ}

def tick (M : ℕ) := 131072*(M+1)
theorem enough (M : ℕ) : 131072*M+131072 ≤ tick M := by unfold tick;omega

def rowCode (l : List I) (size : l.length ≤ 96*M) :
    Engine (row l) ((l.length+1)*tick M) := by
  have big := enough M
  match l with
  | [] =>
    rw [row,List.length_nil]
    exact (Engine.emit _ (fun _ => Read.ret none)).widen (by rw [zero_add,one_mul];omega)
  | i::l =>
    rw [List.length_cons] at size
    rw [row]
    let p := rowCode l (by omega)
    let h := (Engine.emit (fun _ : Unit => some (none : Option (I ⊕ Unit)))
      (fun _ => (Read.ret _).spend 2)).step (Sum.inl i) (Sum.inr ())
    refine (p.connect h id (fun _ => Read.ret _)).widen ?_
    have := row_cost l
    rw [Adder.cost,Adder.cost,List.length_cons,Nat.add_mul (l.length+1) 1,one_mul]
    omega

def chooseAt {n : ℕ} (i j : Fin n) := if j = i then Sum.inl () else Sum.inr j

def compareAt {n : ℕ} (i j : Fin n) : Read (chooseAt i j) (4*n+8) := by
  let z := equal j.val i.val
  have b : z.2+8 ≤ 4*n+8 := by have h : z.2 ≤ 4*(j.val+1) := (equal_ok ..).2;omega
  if hit : z.1 then
    have e := Fin.ext ((equal_ok ..).1.mp hit)
    exact ⟨(.inl (),z.2+8),by simp [chooseAt,e],b⟩
  else
    have e : j ≠ i := fun h => hit ((equal_ok ..).1.mpr (congrArg Fin.val h))
    exact ⟨(.inr j,z.2+8),by simp [chooseAt,e],b⟩

def Rows (A : O → List I) (l : List O) := {v : List (List I) // v = l.map A}
def edges (A : O → List I) (l : List O) := (l.map fun i => (A i).length).sum

def graphCode {n : ℕ} (A : Fin n → List I) (l : List (Fin n)) (v : Rows A l)
    (size : edges A l ≤ 96*M) (rank : n ≤ M) :
    Engine (graph A l) ((2*l.length+edges A l+1)*tick M) := by
  have big := enough M
  match l with
  | [] =>
    rw [graph]
    exact (Engine.emit _ (fun _ => Read.ret none)).widen (by simp [edges];omega)
  | i::l =>
    have ec : edges A (i::l) = (A i).length + edges A l := rfl
    rw [ec] at size
    rw [graph]
    let s := v.val.head (by simp [v.property])
    have e : s = A i := by simp [s,v.property]
    let u : Rows A l := ⟨v.val.tail,by simp [v.property]⟩
    let a := rowCode s (M:=M) (by rw [e];omega)
    let b := graphCode A l u (by omega) rank
    let w := (a.paired b).wired (chooseAt i) (compareAt i)
    have ar : (row s).cost ≤ s.length := row_cost s
    have br : (graph A l).cost ≤ edges A l := graph_cost A l
    have pr := pair_cost (row s) (graph A l)
    have new : 2*(i::l).length + edges A (i::l)+1 =
        (s.length+1)+(2*l.length+edges A l+1)+1 := by rw [List.length_cons,ec,e];omega
    let v := w.widen (q:=(2*(i::l).length+edges A (i::l)+1)*tick M) (by
      rw [new,Nat.add_mul (s.length+1+(2*l.length+edges A l+1)) 1 (tick M),one_mul,Nat.add_mul (s.length+1) _ (tick M)]
      have := congrArg List.length e
      omega)
    exact (congrArg (fun u => Engine (rewire (Compile.pair (row u) (graph A l))
      (chooseAt i)) ((2*(i::l).length+edges A (i::l)+1)*tick M)) e).mp v

end ThinMatmul.RawPort.Repair.Encoder
