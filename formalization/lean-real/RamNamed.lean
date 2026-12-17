import RamRecord
/-! Erase named wires from a supplied Straight.MM. This compiler uses
the supplied equality test, and never enumerates alternative programs.
A wire index is its position in the supplied list. Cost accounting
counts equality probes and calls to the output functions separately
because neither operation is free on an abstract backend. -/
namespace ThinMatmul.WordRAM
open Straight

variable {a b c n : ℕ} {I O : Type}

structure Named (a b c : ℕ) where
  P : MM a b c
  eq : DecidableEq P.W

namespace Named

def emit (u : Named a b c) : Program :=
  letI := u.eq
  ⟨issue (row a b) u.P.x,issue (row b c) u.P.y,
    u.P.wires.entries.map (fun i =>
      (present (row a b) u.P.x i,present (row b c) u.P.y i)),
    issue u.P.wires u.P.z,
    (row a c).entries.map (fun i => present u.P.wires u.P.z i)⟩

def tape (u : Named a b c) : List ℕ := Tape.write u.emit

theorem emitted (u : Named a b c) : u.emit = machine u.P := by
  simp only [emit,issue,present,ordinal_eq]
  rfl

theorem loaded (u : Named a b c) : Tape.read u.tape = some (machine u.P) := by
  rw [tape,Tape.exact_read,emitted]

theorem fits (u : Named a b c) : u.emit.Fits a b c := by rw [emitted];exact machine_fits _

theorem width (u : Named a b c) : u.emit.width a b c = max u.P.work (area a b c) := by
  rw [emitted,Program.width,machine,work_lower]

def probes [DecidableEq I] (s : Schedule I) : Wire I → ℕ
  | some (.inl i) => s.entries.idxOf i + 1
  | _ => 0

theorem probes_le [DecidableEq I] (s : Schedule I) (w : Wire I) : probes s w ≤ s.size := by
  rcases w with _ | (i|j)
  · exact Nat.zero_le _
  · exact List.idxOf_lt_length_iff.mpr (s.covers i)
  · exact Nat.zero_le _

def inProbes [DecidableEq I] (s : Schedule I) (q : Straight.Add I O) :=
  (q.gates.map (fun g => probes s g.2.1 + probes s g.2.2)).sum

def outProbes [DecidableEq I] (s : Schedule I) (q : Straight.Add I O) (t : Schedule O) :=
  (t.entries.map (fun x => probes s (q.out x))).sum

private theorem sum_le (xs : List I) (f : I → ℕ) (m : ℕ) (le : ∀ x, f x ≤ m) :
    (xs.map f).sum ≤ xs.length*m := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons,add_mul,one_mul,List.map_cons,List.sum_cons,add_comm (f x)]
    exact Nat.add_le_add ih (le x)

theorem inProbes_le [DecidableEq I] (s : Schedule I) (q : Straight.Add I O)
    (small : s.size ≤ n) : inProbes s q ≤ 2*q.gates.length*n := by
  exact (sum_le q.gates (fun g => probes s g.2.1 + probes s g.2.2) (n+n) fun x => Nat.add_le_add
    ((probes_le s x.2.1).trans small) ((probes_le s x.2.2).trans small)).trans
    (le_of_eq (by ring))

theorem outProbes_le [DecidableEq I] (s : Schedule I) (q : Straight.Add I O)
    (t : Schedule O) (small : s.size ≤ n) : outProbes s q t ≤ t.size*n :=
  sum_le t.entries (fun x => probes s (q.out x)) n (fun _ => (probes_le ..).trans small)

def comparisons (u : Named a b c) : ℕ :=
  letI := u.eq
  inProbes (row a b) u.P.x + inProbes (row b c) u.P.y +
  outProbes (row a b) u.P.x u.P.wires + outProbes (row b c) u.P.y u.P.wires +
  inProbes u.P.wires u.P.z + outProbes u.P.wires u.P.z (row a c)

def calls (u : Named a b c) := 2*u.P.wires.entries.length + (row a c).entries.length

def operands (u : Named a b c) := 2*u.P.work + a*c

theorem calls_le (u : Named a b c) : u.calls ≤ u.operands := by
  have h : (row a c).entries.length = a*c := by simp [row,Schedule.fin,Schedule.pair]
  rw [calls,h,operands,Bilinear.work,Bilinear.products,Schedule.size]
  omega

theorem comparisons_le (u : Named a b c) (small : u.emit.width a b c ≤ n) :
    u.comparisons ≤ u.operands*n := by
  let _ := u.eq
  rw [width,max_le_iff] at small
  have rows (a b : ℕ) : (row a b).size = a*b := by simp [row]
  have side := small.2
  simp only [area,max_le_iff] at side
  have x : (row a b).size ≤ n := by rw [rows];exact side.1.1
  have y : (row b c).size ≤ n := by rw [rows];exact side.1.2
  have z : u.P.wires.size ≤ n := by
    have p := small.1
    unfold Bilinear.work Bilinear.products at p
    omega
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (inProbes_le _ u.P.x x) (inProbes_le _ u.P.y y))
      (outProbes_le _ u.P.x u.P.wires x)) (outProbes_le _ u.P.y u.P.wires y))
      (inProbes_le _ u.P.z z)) (outProbes_le _ u.P.z (row a c) z)).trans ?_
  rw [rows,operands,Bilinear.work,Bilinear.products]
  exact le_of_eq (by ring)

end Named
end ThinMatmul.WordRAM
