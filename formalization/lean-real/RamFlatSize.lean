import RamFlatRegisters

/-! Size of the register and operand fields after exposing a network.
Unused registers do not enter the bound. A clear has zero arithmetic
cost but occupies an actual input record and is counted here. -/
namespace ThinMatmul.WordRAM.Flat
open Transpose (Network)
variable {I O R : Type} {n : ℕ}

def Move.height : Move → ℕ
  | .add i j => max i j
  | .sub i j => max i j
  | .clear i => i
  | .nop => 0

def Listing.size (L : Listing I O) :=
  L.inputs.length + L.body.length + L.taps.length

def Listing.Bounded (L : Listing I O) (n : ℕ) :=
  (∀ p ∈ L.inputs, p.2 < n) ∧ (∀ v ∈ L.body, v.height < n) ∧
  (∀ p ∈ L.taps, p.2 < n)

theorem refs_length (xs : List (Transpose.Gate Int R)) :
    (xs.flatMap refs).length ≤ 2*xs.length := by
  induction xs with
  | nil => simp
  | cons v xs ih =>
    have h : (refs v).length ≤ 2 := by cases v <;> simp [refs]
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    omega

theorem frozen_size (P : Network Int I O) :
    (freeze P).size = P.inputs.size + P.gates.length + P.outputs.size := by
  simp [Listing.size,freeze,Schedule.size]

theorem short_names (P : Network Int I O) : (names P).length ≤ 2*(freeze P).size := by
  simp only [names,List.length_append,List.length_map,frozen_size,Schedule.size]
  have := refs_length P.gates
  omega

theorem code (P : Network Int I O) (i : P.Reg) :
    index P i < 2*(freeze P).size+1 := by
  let _ := P.eqReg
  exact Nat.lt_succ_of_le (Nat.le_trans (List.idxOf_le_length ..) (short_names P))

theorem frozen_bound (P : Network Int I O) :
    (freeze P).Bounded (2*(freeze P).size+1) := by
  refine ⟨?_,?_,?_⟩
  · intro i h
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
    exact code ..
  · intro i h
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
    cases x with
    | clear i => exact code ..
    | scale => exact Nat.succ_pos _
    | add i j => exact max_lt (code P i) (code P j)
    | sub i j => exact max_lt (code P i) (code P j)
  · intro i h
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
    exact code ..

end ThinMatmul.WordRAM.Flat
