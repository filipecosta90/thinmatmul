import ThinMatmul.ReaderSwapDigit
import ThinMatmul.ReaderSwapTriangular

/-!
# Routing one split

A digit stores its class as well as the position within that class.
The two class enumerations account for every copy. After the swap
the departing and returning classes may differ. The permitted
off-diagonal entries increase the grade by exactly one.
-/

namespace ThinMatmul.ReaderSwap
variable {n v : Nat} {second : Bool}

abbrev Digit (second : Bool) (n : Nat) := (j : Bool) × Fin (width second j n)

def coordinate (hn : 0 < n) : Digit second n → Copy second n
  | ⟨false,i⟩ => ordinary hn i
  | ⟨true,i⟩ => pivot hn i

theorem coordinate_inj (hn : 0 < n) (i j : Digit second n)
    (e : coordinate hn i = coordinate hn j) : i = j := by
  obtain ⟨i,x⟩ := i
  obtain ⟨j,y⟩ := j
  cases i <;> cases j
  · exact congrArg (Sigma.mk false) (ordinary_inj hn e)
  · exact False.elim (ordinary_ne_pivot hn x y e)
  · exact False.elim (ordinary_ne_pivot hn y x e.symm)
  · exact congrArg (Sigma.mk true) (pivot_inj hn e)

theorem coordinate_onto (hn : 0 < n) (z : Copy second n) :
    ∃ i, coordinate hn i = z := by
  rcases partition hn z with ⟨i,h⟩ | ⟨j,h⟩
  · exact ⟨⟨false,i⟩,h⟩
  · exact ⟨⟨true,j⟩,h⟩

def Ready (second : Bool) (n v : Nat) := ∀ j, width second j n ∣ v

theorem ready_rounded (second : Bool) (n v : Nat) :
    Ready second n (rounded second n v) := fun j => round_divides _ j _ _

def route (hn : 0 < n) (d : Ready second n v) (z : Digit second n × Fin v) :
    Digit second n × Fin v :=
  let t := swap (width_pos hn) (d z.1.fst) (z.1.snd,z.2)
  (⟨z.1.fst,t.1⟩,t.2)

theorem route_twice (hn : 0 < n) (d : Ready second n v) (z : Digit second n × Fin v) :
    route hn d (route hn d z) = z := by
  obtain ⟨⟨i,x⟩,y⟩ := z
  exact congrArg (fun t => ((⟨i,t.1⟩ : Digit second n),t.2)) (swap_twice (width_pos hn) (d i) (x,y))

def grade (second branch : Bool) := if second = branch then 1 else 0

/-- From a parent row to a child column, lower on a first move and
    upper on a second move. -/
def allowed (second parent child : Bool) : Prop :=
  parent = child ∨ (parent ≠ second ∧ child = second)

def emit (hn : 0 < n) (d : Ready second n v) (child : Bool)
    (r : Fin v) (c : Fin (returned second child n)) : Digit second n × Fin (next second child n v) :=
  let t := redistribute (width_pos hn) (d child) (r,c)
  (⟨child,t.1⟩,t.2)

theorem route_grade (hn : 0 < n) (d : Ready second n v) (z : Digit second n × Fin v)
    (child : Bool) (c : Fin (returned second child n)) (h : allowed second z.1.fst child) :
    let out := emit hn d child (route hn d z).2 c
    (out.1 = z.1 ∧ out.2.val = z.2.val / width second child n * returned second child n + c.val) ∨
      grade second out.1.fst = grade second z.1.fst + 1 := by
  obtain ⟨⟨j,x⟩,y⟩ := z
  change allowed second j child at h
  rcases h with rfl | ⟨ne,rfl⟩
  · left
    have hswap := diagonal (width_pos hn) (d j) (x,y) c
    have e := congrArg Prod.fst hswap
    have e' := congrArg (fun (b : Fin (width second j n)) => (⟨j,b⟩ : Digit second n)) e
    exact ⟨e',congrArg Fin.val (congrArg Prod.snd hswap)⟩
  · right
    simp [emit,grade,Ne.symm ne]

end ThinMatmul.ReaderSwap
