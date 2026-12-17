import RamFlatSize

/-! A counted interpreter for array-indexed register listings.
Lookup uses the latest update of an address and returns its number
of comparisons. Each step also charges for traversing the current
gate list before appending. No random access to a register oracle
is assumed. -/
namespace ThinMatmul.WordRAM.Flat
open Straight
open Straight.Emit
variable {I O : Type} {n : ℕ}

structure Desk (I : Type) where
  lines : List (Straight.Gate I)
  read : ℕ → ℕ × Wire I
  used : ℕ

namespace Desk
def empty : Desk I := ⟨[],fun _ => (0,none),0⟩

def view (s : Desk I) : State I ℕ := ⟨s.lines,fun i => (s.read i).2⟩

def insert (s : Desk I) (i : ℕ) (v : Wire I) (j : ℕ) :=
  if j = i then (1,v) else
    let z := s.read j
    (z.1+1,z.2)

def add (s : Desk I) (i : ℕ) (sign : Bool) (w : ℕ × Wire I) : Desk I :=
  let z := s.read i
  ⟨s.lines ++ [(sign,z.2,w.2)],s.insert i (some (.inr s.lines.length)),
    s.used + z.1 + w.1 + 2*s.lines.length + 1⟩

def input (s : Desk I) (p : I × ℕ) := s.add p.2 false (0,some (.inl p.1))

def move (s : Desk I) : Move → Desk I
  | .clear i => ⟨s.lines,s.insert i none,s.used+1⟩
  | .add i j => s.add i false (s.read j)
  | .sub i j => s.add i true (s.read j)
  | .nop => ⟨s.lines,s.read,s.used+1⟩

theorem insert_view (s : Desk I) (i : ℕ) (v : Wire I) :
    (fun j => (s.insert i v j).2) = Transpose.put s.view.addr i v := by
  funext j
  by_cases same : j=i <;> simp [insert,view,Transpose.put,same]

theorem add_view (s : Desk I) (i : ℕ) (sign : Bool) (w : ℕ × Wire I) :
    (s.add i sign w).view = Emit.update s.view i sign w.2 := by
  change State.mk _ (fun j => (s.insert i _ j).2) = _
  rw [insert_view]
  rfl

theorem input_view (s : Desk I) (p : I × ℕ) :
    (s.input p).view = loadInput s.view p := s.add_view p.2 _ _

theorem move_view (s : Desk I) (v : Move) :
    (s.move v).view = exec s.view v := by
  cases v with
  | clear i =>
    change State.mk _ (fun j => (s.insert i none j).2) = _
    rw [insert_view]
    rfl
  | add i j => exact s.add_view i false (s.read j)
  | sub i j => exact s.add_view i true (s.read j)
  | nop => rfl

def Bound (s : Desk I) (n : ℕ) : Prop :=
  s.lines.length ≤ n ∧ (∀ i, (s.read i).1 ≤ n) ∧ s.used ≤ 5*n^2

theorem insert_cost {s : Desk I} (h : s.Bound n) (i : ℕ) (v : Wire I) (j : ℕ) :
    (s.insert i v j).1 ≤ n+1 := by
  unfold insert
  split
  · simp
  · exact Nat.succ_le_succ (h.2.1 j)

theorem add_cost {s : Desk I} (h : s.Bound n) (i : ℕ) (sign : Bool)
    (w : ℕ × Wire I) (hw : w.1 ≤ n) : (s.add i sign w).Bound (n+1) := by
  refine ⟨?_,insert_cost h i _,?_⟩
  · simp only [add,List.length_append,List.length_cons,List.length_nil]
    exact Nat.succ_le_succ h.1
  change s.used + (s.read i).1 + w.1 + 2*s.lines.length + 1 ≤ _
  nlinarith only [h.2.2,h.1,h.2.1 i,hw]

theorem move_cost {s : Desk I} (h : s.Bound n) (v : Move) :
    (s.move v).Bound (n+1) := by
  have c : s.used+1 ≤ 5*(n+1)^2 := by nlinarith only [h.2.2,Nat.zero_le n]
  cases v with
  | clear i => exact ⟨Nat.le_succ_of_le h.1,insert_cost h i _,c⟩
  | add i j => exact add_cost h i false _ (h.2.1 j)
  | sub i j => exact add_cost h i true _ (h.2.1 j)
  | nop => exact ⟨Nat.le_succ_of_le h.1,fun i => Nat.le_succ_of_le (h.2.1 i),c⟩

variable {X : Type}
theorem scan (run : Desk I → X → Desk I) (map : State I ℕ → X → State I ℕ)
    (spec : ∀ s i, (run s i).view = map s.view i)
    (inc : ∀ {m : ℕ} {s : Desk I}, s.Bound m → ∀ i, (run s i).Bound (m+1))
    (xs : List X) (s : Desk I) (h : s.Bound n) :
    (xs.foldl run s).view = xs.foldl map s.view ∧ (xs.foldl run s).Bound (n+xs.length) := by
  induction xs generalizing n s with
  | nil => exact ⟨rfl,h⟩
  | cons x xs ih =>
    rw [List.foldl_cons,List.foldl_cons,List.length_cons,show n+(xs.length+1)=n+1+xs.length by omega]
    have f := ih (run s x) (inc h _)
    rw [spec] at f
    exact f

end Desk

def Listing.process (L : Listing I O) := L.body.foldl Desk.move
  (L.inputs.foldl Desk.input Desk.empty)

theorem Listing.process_ok (L : Listing I O) :
    L.process.view = L.finalState ∧ L.process.Bound (L.inputs.length+L.body.length) := by
  obtain ⟨one,small⟩ := Desk.scan Desk.input loadInput Desk.input_view
    (fun h p => Desk.add_cost h p.2 _ _ (Nat.zero_le _)) L.inputs Desk.empty
      (n:=0) ⟨le_rfl,fun _ => le_rfl,le_rfl⟩
  rw [zero_add] at small
  obtain ⟨two,fast⟩ := Desk.scan Desk.move exec Desk.move_view Desk.move_cost L.body _ small
  rw [one] at two
  exact ⟨two,fast⟩



namespace Listing

variable [DecidableEq O]

def fetch (z : Wire I) (o : O) : List (O × Wire I) → Wire I
  | [] => z
  | (j,w)::l => if o=j then w else fetch z o l

def compile (L : Listing I O) : Straight.Add I O :=
  let s := L.process
  let outputs := L.taps.map fun p => (p.1,(s.read p.2).2)
  ⟨s.lines,fun o => fetch (s.read 0).2 o outputs⟩

theorem fetch_spec (s : Desk I) (o : O) (l : List (O × ℕ)) :
    fetch (s.read 0).2 o (l.map fun p => (p.1,(s.read p.2).2)) =
      (s.read (address o l)).2 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨i,j⟩
    rw [List.map_cons,fetch,address]
    split
    · rfl
    · exact ih

theorem compiled (L : Listing I O) : L.compile = L.lower := by
  unfold compile lower
  rw [← L.process_ok.1]
  simp only [fetch_spec]
  rfl

omit [DecidableEq O] in
theorem output_cost (L : Listing I O) :
    (L.taps.map fun p => (L.process.read p.2).1).sum ≤ L.taps.length*L.size := by
  suffices ∀ xs : List (O × ℕ),
      (xs.map fun p => (L.process.read p.2).1).sum ≤ xs.length*L.size from this _
  intro xs
  induction xs with
  | nil => simp
  | cons p xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,add_mul,one_mul,add_comm]
    exact Nat.add_le_add ih ((L.process_ok.2.2.1 _).trans (Nat.le_add_right ..))

/-- Visits include the complete register update pass and materializing
every output wire. The output table can subsequently be read by index.
The denominator in an address tag is two, so indexing and copying a
register field need at most a linear number of bits in the record count. -/
def visits (L : Listing I O) : ℕ :=
  L.size + L.process.used + (L.process.read 0).1 +
    (L.taps.map fun p => (L.process.read p.2).1).sum

omit [DecidableEq O] in
theorem visits_bound (L : Listing I O) : L.visits ≤ 8*(L.size+1)^2 := by
  have a : L.inputs.length + L.body.length ≤ L.size := Nat.le_add_right ..
  have b : L.taps.length ≤ L.size := Nat.le_add_left ..
  have c := L.process_ok.2
  have run := c.2.2.trans (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left a 2))
  have read := L.output_cost.trans (Nat.mul_le_mul_right L.size b)
  have last := (c.2.1 0).trans a
  unfold visits
  nlinarith only [run,read,last,Nat.zero_le L.size]

end Listing
end ThinMatmul.WordRAM.Flat
