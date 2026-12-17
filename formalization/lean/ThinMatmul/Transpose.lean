import ThinMatmul.Circuit

/-!
A linear circuit with shared mutable registers. Each instruction performs one
scalar operation or clears a register. Input ports start with a scatter into
zero registers. Output ports may read a register more than once for free.
-/

namespace ThinMatmul.Transpose
open Lean.Grind
universe u

variable {K : Type u} {I O R : Type}

inductive Gate (K : Type u) (R : Type) where
  | clear (i : R)
  | scale (c : K) (i : R)
  | add (dst src : R)
  | sub (dst src : R)

/-- Binding the scalar outside the returned function shares the operation
    across all future reads. Only the destination changes. -/
def put [DecidableEq R] (x : R → K) (i : R) (a : K) (j : R) : K :=
  if j = i then a else x j

namespace Gate

def cost : Gate K R → Nat
  | .clear _ => 0
  | _ => 1

def run [CommRing K] [DecidableEq R] (x : R → K) : Gate K R → R → K
  | .clear i => put x i 0
  | .scale c i => put x i (c * x i)
  | .add i j => put x i (x i + x j)
  | .sub i j => put x i (x i - x j)

def transpose : Gate K R → Gate K R
  | .clear i => .clear i
  | .scale c i => .scale c i
  | .add i j => .add j i
  | .sub i j => .sub j i

end Gate

def scatter [CommRing K] [DecidableEq R] (port : I → R) (x : I → K)
    (s : List I) : R → K :=
  s.foldl (fun v i => put v (port i) (v (port i) + x i)) (fun _ => 0)

structure Network (K : Type u) (I O : Type) where
  Reg : Type
  eqReg : DecidableEq Reg
  regs : Schedule Reg
  distinct : regs.entries.Nodup
  inputs : Schedule I
  outputs : Schedule O
  inDistinct : inputs.entries.Nodup
  outDistinct : outputs.entries.Nodup
  input : I → Reg
  output : O → Reg
  gates : List (Gate K Reg)

namespace Network

def cost (C : Network K I O) : Nat :=
  C.inputs.size + (C.gates.map Gate.cost).sum

def eval [CommRing K] (C : Network K I O) (x : I → K) : O → K :=
  letI := C.eqReg
  let init := scatter C.input x C.inputs.entries
  let v := C.gates.foldl Gate.run init
  fun o => v (C.output o)

def transpose (C : Network K I O) : Network K O I where
  Reg := C.Reg
  eqReg := C.eqReg
  regs := C.regs
  distinct := C.distinct
  inputs := C.outputs
  outputs := C.inputs
  inDistinct := C.outDistinct
  outDistinct := C.inDistinct
  input := C.output
  output := C.input
  gates := C.gates.reverse.map Gate.transpose

end Network
end ThinMatmul.Transpose


namespace ThinMatmul.Transpose
open Lean.Grind
universe u

variable {K : Type u} [CommRing K] {I O R : Type}

/-- The bilinear pairing, with one term per scheduled index. -/
def pairing (l : List I) (x y : I → K) : K :=
  (l.map (fun i => x i * y i)).sum

theorem pairing_swap (l : List I) (x y : I → K) :
    pairing l x y = pairing l y x := by
  unfold pairing
  have h : ∀ i, x i * y i = y i * x i := by intro i; grind
  simp only [h]

variable [DecidableEq R]

theorem pairing_put (s : Schedule R) (hs : s.entries.Nodup) (x y : R → K)
    (i : R) (a : K) :
    pairing s.entries (put x i a) y =
      pairing s.entries x y + (a - x i) * y i := by
  have apply_put : ∀ l : List R, l.Nodup → i ∈ l →
      pairing l (put x i a) y = pairing l x y + (a - x i) * y i := by
    intro l
    induction l with
    | nil => simp
    | cons j l ih =>
      intro h hi
      obtain ⟨hj, hl⟩ := List.nodup_cons.mp h
      by_cases eq : j = i
      · subst j
        have same : l.map (fun j => put x i a j * y j) = l.map (fun j => x j * y j) := by
          apply List.map_congr_left
          intro k hk
          have hki : k ≠ i := by intro e; exact hj (e ▸ hk)
          simp [put, hki]
        simp only [pairing, List.map_cons, List.sum_cons, same]
        simp only [put, ↓reduceIte]
        grind
      · have hi' : i ∈ l := by simpa [Ne.symm eq] using hi
        have h := ih hl hi'
        simp only [pairing, List.map_cons, List.sum_cons] at h ⊢
        rw [h]
        simp only [put, eq, ↓reduceIte]
        grind
  exact apply_put _ hs (s.covers i)

theorem Gate.run_transpose (s : Schedule R) (hs : s.entries.Nodup)
    (g : Gate K R) (x y : R → K) :
    pairing s.entries (g.run x) y = pairing s.entries x (g.transpose.run y) := by
  rw [pairing_swap _ x]
  cases g <;> simp only [Gate.transpose, Gate.run, pairing_put s hs]
  all_goals rw [pairing_swap _ x]; grind

theorem program_transpose (s : Schedule R) (hs : s.entries.Nodup)
    (l : List (Gate K R)) (x y : R → K) :
    pairing s.entries (l.foldl Gate.run x) y =
    pairing s.entries x ((l.reverse.map Gate.transpose).foldl Gate.run y) := by
  induction l generalizing x with
  | nil => rfl
  | cons g t ih =>
    simp only [List.foldl_cons, List.reverse_cons, List.map_append, List.map_singleton,
      List.foldl_append, List.foldl_nil]
    rw [ih, g.run_transpose s hs]

theorem scatter_pairing (s : Schedule R) (hs : s.entries.Nodup)
    (port : I → R) (l : List I) (x : I → K) (y : R → K) :
    pairing s.entries (scatter port x l) y = pairing l x (fun i => y (port i)) := by
  let f := fun (v : R → K) (i : I) => put v (port i) (v (port i) + x i)
  have aux : ∀ m : List I, ∀ init : R → K,
      pairing s.entries (m.foldl f init) y =
      pairing s.entries init y + pairing m x (fun i => y (port i)) := by
    intro m
    induction m with
    | nil => intro; simp [pairing]; grind
    | cons i m ih =>
      intro init
      rw [List.foldl_cons, ih]
      dsimp [f]
      rw [pairing_put s hs]
      simp only [pairing, List.map_cons, List.sum_cons]
      grind
  have hz : pairing s.entries (fun _ => 0) y = 0 := by
    induction s.entries with
    | nil => rfl
    | cons i t ih =>
      simp only [pairing, List.map_cons, List.sum_cons] at ih ⊢
      grind
  exact (aux l (fun _ => 0)).trans (by rw [hz]; grind)

end ThinMatmul.Transpose

namespace ThinMatmul.Transpose
open Lean.Grind
universe u
variable {K : Type u} {I O R : Type}

theorem Gate.cost_transpose (g : Gate K R) : g.transpose.cost = g.cost := by
  cases g <;> rfl

namespace Network

/-- Transposition charges one accumulation per output port of the original
    circuit. It saves the original input scatter and preserves all gate costs. -/
theorem cost_transpose (C : Network K I O) :
    C.transpose.cost + C.inputs.size = C.cost + C.outputs.size := by
  have hcost : ∀ l : List (Gate K C.Reg),
      ((l.reverse.map Gate.transpose).map Gate.cost).sum = (l.map Gate.cost).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons g l ih =>
      simp only [List.reverse_cons, List.map_append, List.map_nil,
        List.sum_append, List.sum_nil, Gate.cost_transpose, ih,
        List.map_cons, List.sum_cons]
      omega
  simp only [cost, transpose, hcost]
  omega

/-- If the forward arithmetic and output count each fit a budget, then the
    transpose costs at most twice that budget. -/
theorem cost_transpose_le (C : Network K I O) {budget : Nat}
    (hcost : C.cost ≤ budget) (houtputs : C.outputs.size ≤ budget) :
    C.transpose.cost ≤ 2 * budget := by
  have := C.cost_transpose
  omega

variable [CommRing K]

/-- Transpose identity on arbitrary inputs, including coincident port locations. -/
theorem eval_transpose (C : Network K I O) (x : I → K) (y : O → K) :
    pairing C.outputs.entries (C.eval x) y =
    pairing C.inputs.entries x (C.transpose.eval y) := by
  letI := C.eqReg
  let a := scatter C.input x C.inputs.entries
  let b := scatter C.output y C.outputs.entries
  let f := C.gates.foldl Gate.run a
  let r := (C.gates.reverse.map Gate.transpose).foldl Gate.run b
  calc
    _ = pairing C.outputs.entries y (C.eval x) := pairing_swap _ _ _
    _ = pairing C.regs.entries b f :=
        (scatter_pairing C.regs C.distinct C.output C.outputs.entries y f).symm
    _ = pairing C.regs.entries f b := pairing_swap _ _ _
    _ = pairing C.regs.entries a r := program_transpose C.regs C.distinct C.gates a b
    _ = _ := scatter_pairing C.regs C.distinct C.input C.inputs.entries x r

end Network
end ThinMatmul.Transpose

namespace ThinMatmul.Transpose
open Lean.Grind
universe u
variable {K : Type u} [CommRing K] {I O : Type}

/-- A coordinate input. -/
def basis [DecidableEq I] (i : I) : I → K :=
  put (fun _ => 0) i 1

theorem pairing_basis [DecidableEq I] (s : Schedule I) (hs : s.entries.Nodup)
    (i : I) (y : I → K) :
    pairing s.entries (basis i) y = y i := by
  have zero : pairing s.entries (fun _ => 0) y = 0 := by
    induction s.entries with
    | nil => rfl
    | cons i t ih =>
      simp only [pairing, List.map_cons, List.sum_cons] at ih ⊢
      grind
  rw [basis, pairing_put _ hs, zero]
  grind

namespace Network

/-- Each transposed output is the inner product with the corresponding
    column of the original map. This statement needs no linearity hypothesis. -/
theorem transpose_apply [DecidableEq I] (C : Network K I O) (i : I) (y : O → K) :
    C.transpose.eval y i =
    (C.outputs.entries.map (fun o => C.eval (basis i) o * y o)).sum := by
  have h := C.eval_transpose (basis i) y
  rw [pairing_basis _ C.inDistinct] at h
  exact h.symm

/-- The matrix entries of the compiled circuit are transposed exactly. -/
theorem transpose_entry [DecidableEq I] [DecidableEq O]
    (C : Network K I O) (i : I) (o : O) :
    C.transpose.eval (basis o) i = C.eval (basis i) o := by
  have h := C.eval_transpose (basis i) (basis o)
  rw [pairing_swap C.outputs.entries, pairing_basis _ C.outDistinct,
    pairing_basis _ C.inDistinct] at h
  exact h.symm

/-- A single forward witness for a specified collection of rows gives one
    reverse program for every corresponding output, including all sharing.
    This form can be applied once a scan circuit has been built in this language. -/
theorem transpose_of_rows [DecidableEq I]
    (C : Network K I O) (A : O → I → K) (h : ∀ i o, C.eval (basis i) o = A o i) :
    (∀ (y : O → K) (i : I), C.transpose.eval y i =
      (C.outputs.entries.map (fun o => A o i * y o)).sum) ∧
    C.transpose.cost ≤ C.cost + C.outputs.size := by
  constructor
  · intro y i
    simp only [C.transpose_apply, h]
  · have := C.cost_transpose
    omega

end Network
end ThinMatmul.Transpose

namespace ThinMatmul.Transpose

/-- Two output ports share a register. The first update doubles an input,
    the second uses this new value in another register. -/
private def exampleCircuit : Network Int Bool Bool where
  Reg := Bool
  eqReg := inferInstance
  regs := .bits
  distinct := by decide
  inputs := .bits
  outputs := .bits
  inDistinct := by decide
  outDistinct := by decide
  input := id
  output := fun _ => true
  gates := [.add false false, .sub true false, .scale 3 true, .clear false]

example : exampleCircuit.eval (fun i => if i then 10 else 3) true = 12 := by decide
example : exampleCircuit.transpose.eval (fun i => if i then 2 else 3) true = 15 := by decide
example : exampleCircuit.transpose.eval (fun i => if i then 2 else 3) false = -30 := by decide
example : exampleCircuit.transpose.cost = 5 := by decide

end ThinMatmul.Transpose
