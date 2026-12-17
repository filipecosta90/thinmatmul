import RamGapClock
import StraightEmit

/-! A register machine with arbitrary labels is compiled by scanning
only the occurrences of names in the input, gate and output records.
Its register universe, including arbitrarily many unused registers,
is never enumerated. The resulting arrays use natural addresses. -/
namespace ThinMatmul.WordRAM.Flat
open Straight
open Transpose (Network)
open Straight.Emit
variable {I O R : Type}

inductive Move where
  | clear (i : ℕ)
  | add (i j : ℕ)
  | sub (i j : ℕ)
  | nop

def refs : Transpose.Gate Int R → List R
  | .clear i => [i]
  | .add i j => [i,j]
  | .sub i j => [i,j]
  | .scale _ _ => []

def instruction (w : R → ℕ) : Transpose.Gate Int R → Move
  | .clear i => .clear (w i)
  | .add i j => .add (w i) (w j)
  | .sub i j => .sub (w i) (w j)
  | .scale _ _ => .nop

def exec (v : State I ℕ) : Move → State I ℕ
  | .clear i => ⟨v.gates,Transpose.put v.addr i none⟩
  | .add i j => update v i false (v.addr j)
  | .sub i j => update v i true (v.addr j)
  | .nop => v

def loadInput (v : State I ℕ) (p : I × ℕ) : State I ℕ :=
  update v p.2 false (some (.inl p.1))

structure Listing (I O : Type) where
  inputs : List (I × ℕ)
  body : List Move
  taps : List (O × ℕ)

def address [DecidableEq O] (o : O) : List (O × ℕ) → ℕ
  | [] => 0
  | (x,j)::xs => if o=x then j else address o xs

def Listing.finalState (L : Listing I O) :=
  L.body.foldl exec (L.inputs.foldl loadInput blank)

def Listing.lower [DecidableEq O] (L : Listing I O) : Straight.Add I O :=
  let z := L.finalState
  ⟨z.gates,fun i => z.addr (address i L.taps)⟩

def names (P : Network Int I O) : List P.Reg :=
  P.inputs.entries.map P.input ++ P.gates.flatMap refs ++ P.outputs.entries.map P.output

def index (P : Network Int I O) (r : P.Reg) : ℕ :=
  letI := P.eqReg
  (names P).idxOf r

def freeze (P : Network Int I O) : Listing I O :=
  ⟨P.inputs.entries.map (fun i => (i,index P (P.input i))),
   P.gates.map (instruction (index P)),
   P.outputs.entries.map (fun o => (o,index P (P.output o)))⟩

def Sync (l : List R) (w : R → ℕ) (s : State I R) (t : State I ℕ) :=
  s.gates = t.gates ∧ ∀ i ∈ l, s.addr i = t.addr (w i)

theorem address_map [DecidableEq O] (o : O) (os : List O) (f : O → ℕ) (h : o ∈ os) :
    address o (os.map fun i => (i,f i)) = f o := by
  induction os with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.map_cons,address]
    split
    · next eq => rw [eq]
    · next ne => exact ih ((List.mem_cons.mp h).resolve_left ne)

variable {l : List R} {w : R → ℕ} {s : State I R} {t : State I ℕ}
  (unique : ∀ i ∈ l, ∀ j ∈ l, w i = w j → i = j)

include unique
variable [DecidableEq R]

theorem write (sync : Sync l w s t) {i : R} (hi : i ∈ l) (v : Wire I) :
    ∀ j ∈ l, Transpose.put s.addr i v j = Transpose.put t.addr (w i) v (w j) := by
  intro j hj
  by_cases h : j = i
  · subst j;simp [Transpose.put]
  · have ne := mt (unique j hj i hi) h
    simp only [Transpose.put,ite_eq_right h,ite_eq_right ne,sync.2 j hj]

theorem step (sync : Sync l w s t) {i : R} (hi : i ∈ l) (v : Wire I) (neg : Bool) :
    Sync l w (update s i neg v) (update t (w i) neg v) := by
  unfold update Sync
  simp only [sync.1,sync.2 i hi,true_and]
  exact write unique sync hi _

theorem inputs (f : I → R) (xs : List I) (cover : ∀ x ∈ xs, f x ∈ l)
    (sync : Sync l w s t) : Sync l w (xs.foldl (init f) s)
      ((xs.map fun i => (i,w (f i))).foldl loadInput t) := by
  induction xs generalizing s t with
  | nil => exact sync
  | cons i xs ih =>
    rw [List.foldl_cons,List.map_cons,List.foldl_cons]
    exact ih (fun x h => cover _ (List.mem_cons_of_mem _ h))
      (step unique sync (cover i List.mem_cons_self) _ _)

theorem run (gs : List (Transpose.Gate Int R)) (cover : ∀ i ∈ gs.flatMap refs, i ∈ l)
    (sync : Sync l w s t) : Sync l w (gs.foldl Emit.issue s)
      ((gs.map (instruction w)).foldl exec t) := by
  induction gs generalizing s t with
  | nil => exact sync
  | cons g gs ih =>
    rw [List.flatMap_cons] at cover
    rw [List.foldl_cons,List.map_cons,List.foldl_cons]
    apply ih (fun _ h => cover _ (List.mem_append_right _ h))
    have hg : ∀ i ∈ refs g, i ∈ l := fun i h => cover _ (List.mem_append_left _ h)
    cases g with
    | scale => exact sync
    | clear i => exact ⟨sync.1,write unique sync (hg i (by simp [refs])) _⟩
    | add i j =>
      rw [Emit.issue,instruction,exec,sync.2 j (hg j (by simp [refs]))]
      exact step unique sync (hg i (by simp [refs])) _ _
    | sub i j =>
      rw [Emit.issue,instruction,exec,sync.2 j (hg j (by simp [refs]))]
      exact step unique sync (hg i (by simp [refs])) _ _

omit unique in
theorem frozen (P : Network Int I O) [DecidableEq O] :
    (freeze P).lower = Emit.lower P := by
  let _ := P.eqReg
  have valid : ∀ i ∈ names P, ∀ j ∈ names P, index P i = index P j → i = j := by
    intro i hi j hj hit
    unfold index at hit
    have h := List.getElem?_idxOf hi
    rw [hit,List.getElem?_idxOf hj] at h
    exact (Option.some.inj h).symm
  have state : Sync (names P) (index P) (finish P) (freeze P).finalState := by
    apply run valid P.gates (fun i h => List.mem_append_left _
      (List.mem_append_right _ h))
    apply inputs valid P.input P.inputs.entries
    · intro x h
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem h))
    exact ⟨rfl,fun _ _ => rfl⟩
  unfold Listing.lower Emit.lower
  dsimp only
  rw [← state.1]
  congr 1
  funext i
  change (freeze P).finalState.addr
    (address i (P.outputs.entries.map (fun o => (o,index P (P.output o))))) = _
  rw [address_map i _ (fun o => index P (P.output o)) (P.outputs.covers i)]
  exact (state.2 _ (List.mem_append_right _ (List.mem_map_of_mem (P.outputs.covers i)))).symm

end ThinMatmul.WordRAM.Flat
