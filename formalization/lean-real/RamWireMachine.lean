import RamWireMemory

/-! Sequential register-machine compiler on bit-list records. Keep
the register tape newest-first and the output gates on a stack.
One more emitted gate increments the address string by one bit.
No branch depends on the metering counters. -/
namespace ThinMatmul.WordRAM.Flat.Physical
open Straight Straight.Emit
variable {A B : Type}

inductive Op where
  | idle
  | kill (atKey : Bits)
  | load (atKey label : Bits)
  | combine (minus : Bool) (atKey source : Bits)

def command : Move → Op
  | .clear i => .kill (num i)
  | .add i j => .combine false (num i) (num j)
  | .sub i j => .combine true (num i) (num j)
  | .nop => .idle

def start (u : Port A) (p : A × ℕ) : Op := .load (num p.2) (u.put p.1)

structure Store where
  next : Bits
  stack : List Line
  mem : List Cell
  cost : ℕ

namespace Store

def empty : Store := ⟨[],[],[],0⟩

def read (s : Store) (key : Bits) : Bits × ℕ :=
  let z := fetch key [] s.mem
  (z.1,8*(key.length+1+z.2))

/-- 16 scans of each bit field allow for reading the operand records,
copying and rewinding the scratch tapes, writing two output operands,
and recording the current address followed by its increment. -/
def emit (s : Store) (minus : Bool) (key : Bits) (w : Bits × ℕ) : Store :=
  let z := s.read key
  let g := (minus,z.1,w.1)
  let r := 16*(key.length+z.1.length+w.1.length+s.next.length+4)
  ⟨true::s.next,g::s.stack,(key,true::s.next)::s.mem,s.cost+z.2+w.2+r⟩

def run (s : Store) : Op → Store
  | .idle => {s with cost := s.cost+4}
  | .kill i => ⟨s.next,s.stack,(i,[])::s.mem,s.cost+8*(i.length+1)⟩
  | .load i label => s.emit false i (false::label,0)
  | .combine minus i j => s.emit minus i (s.read j)

def Sync (u : Port A) (s : Store) (t : State A ℕ) :=
  s.next = num t.gates.length ∧ s.stack = (t.gates.map u.line).reverse ∧
  ∀ j, (s.read (num j)).1 = u.signal (t.addr j)

variable {u : Port A} {s : Store} {t : State A ℕ}

theorem initial (u : Port A) : Sync u empty blank :=
  ⟨rfl,rfl,fun _ => rfl⟩

theorem record (h : Sync u s t) (i : ℕ) (x : Wire A) (j : ℕ) :
    (fetch (num j) [] ((num i,u.signal x)::s.mem)).1 =
      u.signal (Transpose.put t.addr i x j) := by
  simp only [fetch_eq,same_num,Transpose.put]
  split
  · rfl
  · exact h.2.2 _

theorem emit_ok (h : Sync u s t) (i : ℕ) (minus : Bool) (p : Bits × ℕ)
    (x : Wire A) (eq : p.1 = u.signal x) :
    Sync u (s.emit minus (num i) p) (update t i minus x) := by
  refine ⟨?_,?_,?_⟩
  · simp only [emit,update,h.1,List.length_append,List.length_cons,List.length_nil,num]
  · simp only [emit,h.2.1,h.2.2,eq,update,List.map_append,List.map_cons,List.map_nil,
      List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append]
    rfl
  · intro j
    simp only [read,emit,h.1,update]
    exact record h i (some (.inr t.gates.length)) j

theorem run_input (h : Sync u s t) (p : A × ℕ) :
    Sync u (s.run (start u p)) (loadInput t p) :=
  emit_ok h _ _ _ (some (.inl p.1)) rfl

theorem run_move (h : Sync u s t) (p : Move) :
    Sync u (s.run (command p)) (exec t p) := by
  cases p with
  | nop => exact ⟨h.1,h.2.1,h.2.2⟩
  | clear i => exact ⟨h.1,h.2.1,record h i none⟩
  | add i j => exact emit_ok h i false _ _ (h.2.2 j)
  | sub i j => exact emit_ok h i true _ _ (h.2.2 j)

theorem loop {X : Type} (op : X → Op) (step : State A ℕ → X → State A ℕ)
    (good : ∀ {s t}, Sync u s t → ∀ x, Sync u (s.run (op x)) (step t x))
    (h : Sync u s t) (l : List X) :
    Sync u ((l.map op).foldl run s) (l.foldl step t) := by
  induction l generalizing s t with
  | nil => exact h
  | cons x l ih => exact ih (good h x)

end Store

def instructions (u : Port A) (L : Listing A B) :=
  L.inputs.map (start u) ++ L.body.map command

def execute (u : Port A) (L : Listing A B) :=
  (instructions u L).foldl Store.run Store.empty

theorem execute_ok (u : Port A) (L : Listing A B) :
    Store.Sync u (execute u L) L.finalState := by
  rw [execute,instructions,List.foldl_append]
  exact Store.loop command exec Store.run_move
    (Store.loop (start u) loadInput Store.run_input (Store.initial u) L.inputs) L.body

end ThinMatmul.WordRAM.Flat.Physical
