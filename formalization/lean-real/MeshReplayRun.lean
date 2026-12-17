import MeshReplayPage

/-! Assemble the simultaneous integer network from a flat finite file.
The only runtime arguments are natural dimensions and the serialized
pages. The legality proof is erased. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 6500
set_option cleanup.letToHave false
namespace ThinMatmul.Aspect.Mesh.Trace.Replay
open Scale IntegralAlgebra IntegralPlain ShortListScale SmoothOrders
variable {n d C A I x y k r P b v p : ℕ} {z : Size}

abbrev Pages (n r : ℕ) := choices n → Page r

def compile (n I x y k r P v b p : ℕ) (hr : 0<r) (ts : Pages n r)
    (legal : ∀ i, ((ts i).read I x y k P hr).Legal v b p) : Straight.Sim I x y k :=
  Engine.emit (B:=budget r v b p) (fun i => (ts i).modulus)
    (fun i => ((ts i).issued hr (legal i)).1)
    (fun i => ((ts i).issued hr (legal i)).2.val)

def scan (i : choices n) : List (choices n) → List (Page r) → Page r
  | j::js, t::ts => if j=i then t else scan i js ts
  | _,_ => ⟨1,⟨[],[],[],[]⟩,0⟩

def expand (n : ℕ) (l : List (Page r)) : Pages n r := fun i => scan i (indices n) l

theorem expand_written (ts : Pages n r) :
    expand n ((indices n).map ts) = ts := by
  funext i
  unfold expand
  have hi : i ∈ indices n := by simp [indices]
  generalize indices n = l at *
  induction l with
  | nil => exact False.elim (List.not_mem_nil hi)
  | cons a l ih =>
    rw [List.map_cons,scan]
    split
    · subst a; rfl
    exact ih ((List.mem_cons.mp hi).resolve_left (by grind))

def issue (n I x y k r P v b p : ℕ) (hr : 0<r) (ts : List (Page r))
    (h : ∀ i, ((expand n ts i).read I x y k P hr).Legal v b p) :
    Straight.Sim I x y k :=
  compile n I x y k r P v b p hr (expand n ts) h

variable (u : Itinerary z C A n d) (hn : 513≤n) (hd : Φ n≤d)
attribute [local csimp] Engine.amount_eq Engine.stretch_eq

def pages : List (Page (resources C n d)) := (indices n).map (write u hn hd)

theorem valid (i : choices n) :
    ((expand n (pages u hn hd) i).read u.num (u.width .y) (u.width .z) (u.width .x)
      (BodyColumns.width d) (JointTable.resource_pos C n d)).Legal
      (resources C n d * expense d^5) (n^29) (expense d) := by
  rw [pages,expand_written]
  exact legal u hn hd i

def engine : Straight.Sim u.num (u.width .y) (u.width .z) (u.width .x) :=
  issue n _ _ _ _ _ _ _ _ _ (JointTable.resource_pos C n d) (pages u hn hd) (valid u hn hd)

theorem collected : engine u hn hd = Engine.circuit u hn hd := by
  have eq (ts : Pages n (resources C n d)) (e : ts = write u hn hd)
      (h : ∀ i, ((ts i).read u.num (u.width .y) (u.width .z) (u.width .x)
        (BodyColumns.width d) (JointTable.resource_pos C n d)).Legal
        (resources C n d * expense d^5) (n^29) (expense d)) :
      compile n _ _ _ _ _ _ _ _ _ (JointTable.resource_pos C n d) ts h =
        Engine.circuit u hn hd := by
    subst ts
    have E : (fun i => (write u hn hd i).issued (JointTable.resource_pos C n d) (h i)) =
        (fun i => (Engine.scripts u hn hd i).supplied) := funext (supply_eq u hn hd)
    let emit := fun A : (∀ i : choices n, PackedSource (write u hn hd i).modulus u.num
        (u.width .y) (u.width .z) (u.width .x) (resources C n d)
        (resources C n d * expense d^5) (n^29) (expense d)) =>
      Engine.emit (B:=Engine.allowed C n d) (fun i => (write u hn hd i).modulus)
        (fun i => (A i).1) (fun i => (A i).2.val)
    exact congrArg emit E
  exact eq _ (expand_written _) (valid u hn hd)

end ThinMatmul.Aspect.Mesh.Trace.Replay
