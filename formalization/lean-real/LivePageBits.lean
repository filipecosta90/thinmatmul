import LivePages

/-! Two-bit instructions for the three address pages. Addresses and
the read counter use unary stacks. Each instruction adds one mark or
moves a completed stack to the next level by a single cons. -/
namespace ThinMatmul.LiveCap.Inventory.Tape
abbrev Cell := Bool × Bool
def tick : Cell := (false,false)
def endValue : Cell := (false,true)
def endRow : Cell := (true,false)
def endPage : Cell := (true,true)
abbrev State := ℕ × List ℕ × Page × File

def next (p : State) : Cell → State
  | (false,false) => (p.1+1,p.2)
  | (false,true) => (0,p.1::p.2.1,p.2.2)
  | (true,false) => (0,[],p.2.1::p.2.2.1,p.2.2.2)
  | (true,true) => (0,[],[],p.2.2.1::p.2.2.2)

def run (c : List Cell) (q : State) : State × ℕ :=
  match c with
  | [] => (q,0)
  | a::t => let f := run t (next q a); (f.1,f.2+2)

theorem count (c : List Cell) (q : State) : (run c q).2 = 2*c.length := by
  induction c generalizing q with
  | nil => rfl
  | cons a c ih =>
    rw [run,List.length_cons,Nat.mul_succ]
    exact congrArg (·+2) (ih _)

private theorem seq (a b : List Cell) (q : State) :
    (run (a++b) q).1 = (run b (run a q).1).1 := by
  induction a generalizing q with
  | nil => rfl
  | cons x a ih => exact ih (next q x)

def entry (x : ℕ) := List.replicate x tick ++ [endValue]
def row (r : List ℕ) := r.reverse.flatMap entry ++ [endRow]
def page (p : Page) := p.reverse.flatMap row ++ [endPage]
def encode (f : File) := f.reverse.flatMap page

private theorem marks (x a : ℕ) (r : List ℕ) (p : Page) (f : File) :
    (run (List.replicate x tick) (a,r,p,f)).1 = (a+x,r,p,f) := by
  induction x generalizing a with
  | zero => rfl
  | succ x ih =>
    rw [List.replicate_succ,run]
    exact (ih (a+1)).trans (by rw [add_assoc,add_comm 1])

theorem address (x : ℕ) (r : List ℕ) (p : Page) (f : File) :
    (run (entry x) (0,r,p,f)).1 = (0,x::r,p,f) := by
  rw [entry,seq,marks,zero_add];rfl

private theorem readRow (r : List ℕ) (p : Page) (f : File) :
    (run (r.reverse.flatMap entry) (0,[],p,f)).1 = (0,r,p,f) := by
  induction r with
  | nil => rfl
  | cons x r ih =>
    rw [List.reverse_cons,List.flatMap_append,List.flatMap_singleton,seq,ih,address]

private theorem readPage (p : Page) (f : File) :
    (run (p.reverse.flatMap row) (0,[],[],f)).1 = (0,[],p,f) := by
  induction p with
  | nil => rfl
  | cons r p ih =>
    rw [List.reverse_cons,List.flatMap_append,List.flatMap_singleton,seq,ih,row,seq,readRow]
    rfl

theorem unpack (f : File) : (run (encode f) (0,[],[],[])).1 = (0,[],[],f) := by
  unfold encode
  induction f with
  | nil => rfl
  | cons p f ih =>
    rw [List.reverse_cons,List.flatMap_append,List.flatMap_singleton,seq,ih,page,seq,readPage]
    rfl

variable {N : ℕ} {f : File}

private theorem charge {A : Type} {k : ℕ} (l : List A) (g : A → List Cell)
    (h : ∀ a ∈ l, (g a).length ≤ k) : (l.reverse.flatMap g).length ≤ l.length*k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.reverse_cons,List.flatMap_append,List.flatMap_singleton,List.length_append,
      List.length_cons,Nat.succ_mul]
    exact Nat.add_le_add (ih fun b hb => h b (List.mem_cons_of_mem a hb)) (h a List.mem_cons_self)

def budget (N : ℕ) := 2 * (3 * (N^2068 * (N^18944 * (N^18944 + 1) + 1) + 1))

theorem bounded (h : Bounded N f) :
    (run (encode f) (0,[],[],[])).2 ≤ budget N := by
  rw [count,budget,← h.axes]
  apply Nat.mul_le_mul_left
  apply charge
  intro p hp
  have a := h.rows _ hp
  rw [page,List.length_append]
  apply Nat.add_le_add_right
  apply le_trans _ (Nat.mul_le_mul_right _ a.count)
  apply charge
  intro r hr
  rw [row,List.length_append]
  apply Nat.add_le_add_right
  apply le_trans _ (Nat.mul_le_mul_right _ (a.widths r hr))
  apply charge
  intro x hx
  rw [entry,List.length_append,List.length_replicate]
  exact Nat.add_le_add_right (a.values r hr x hx).le _

end ThinMatmul.LiveCap.Inventory.Tape
