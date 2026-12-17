import RamSearch

/-! Executable extraction of a first-order program from a searched
template. The physical program contains no wire names, functions or
decidable-equality dictionaries. -/
namespace ThinMatmul.WordRAM
open Straight
variable {a b c n : ℕ} {I O : Type}

def ordinal [DecidableEq I] (s : Schedule I) (n : ℕ) : Wire I → Port
  | none => none
  | some (.inl i) => some (.inl (s.entries.idxOf i))
  | some (.inr j) => if j < n then some (.inr j) else none

theorem ordinal_eq [d : DecidableEq I] (s : Schedule I) (n : ℕ) :
    ordinal s n = number s n := by
  have e : d = Classical.typeDecidableEq I := Subsingleton.elim ..
  subst d
  funext i
  rcases i with _ | (_|_) <;> rfl

def issue [DecidableEq I] (s : Schedule I) (P : Straight.Add I O) :=
  P.gates.map (fun v => (v.1,ordinal s P.gates.length v.2.1,ordinal s P.gates.length v.2.2))

def present [DecidableEq I] (s : Schedule I) (P : Straight.Add I O) (o : O) :=
  ordinal s P.gates.length (P.out o)

def Bundle.emit (u : Bundle a b c) : Program :=
  ⟨issue (row a b) u.x,issue (row b c) u.y,
   (List.finRange u.k).map (fun i =>
     (present (row a b) u.x i,present (row b c) u.y i)),
   issue (Schedule.fin u.k) u.z,
   (row a c).entries.map (fun i => present (Schedule.fin u.k) u.z i)⟩

theorem emit_eq (u : Bundle a b c) : u.emit = machine u.template := by
  simp only [Bundle.emit,issue,present,ordinal_eq]
  rfl

def generate (a b c n : ℕ) := (search a b c n).map Bundle.emit

theorem generate_ok {P : MM a b c} (small : P.work ≤ n) (ok : P.Correct) :
    ∃ (F : Program) (Q : MM a b c), generate a b c n = some F ∧ F = machine Q ∧
      Q.Correct ∧ F.Fits a b c ∧ F.work ≤ n := by
  obtain ⟨u,hit,sm,good⟩ := search_correct small ok
  refine ⟨u.emit,u.template,?_,emit_eq _,good,?_,?_⟩
  · rw [generate,hit];rfl
  · rw [emit_eq];exact machine_fits _
  · rw [emit_eq,machine,work_lower];exact sm

end ThinMatmul.WordRAM
