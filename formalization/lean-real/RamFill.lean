import RamUnary

/-! All preprocessing codes depend on the coordinate layout alone. The
two input registers of a table builder contain the current small arguments,
not any of the unknown ring multiplication constants. -/
namespace ThinMatmul.WordRAM
open PackedRam (width width_bounds lanes lane_bits blocks blocks_bounds blocks_min)
open Finset (range)

variable {A B : Type} {s t n m N h u v C : ℕ}

variable {X : Type} [AddCommGroup A] {l : List (Digit A)} {W : ℕ}
    {R : X → ROM} {x y : X → ℕ}


abbrev Unary (C : ℕ) := Fin C → Code
abbrev Binary (C : ℕ) := Fin C → Fin C → Code

def runUnary (W h : ℕ) (p : Unary C) : List ℕ :=
  tabulate (C*2^h) (fun i =>
    if a : i/2^h < C then (p ⟨i/2^h,a⟩).eval W (fun _ => []) (i%2^h) 0 else 0)

def runBinary (W h : ℕ) (p : Binary C) (data : ROM) : List ℕ :=
  tabulate (productSize h C) (fun v =>
    let q := v/2^h
    let r := q/2^h
    if a : r/C < C ∧ r%C < C then
      (p ⟨r/C,a.1⟩ ⟨r%C,a.2⟩).eval W data (q%2^h) (v%2^h)
    else 0)

theorem tabulate_ext {f g : ℕ → ℕ} (h : ∀ i < n,
    f i = lookup (tabulate n g) i) : tabulate n f = tabulate n g := by
  apply List.map_congr_left
  intro i hi
  exact (h i (List.mem_range.mp hi)).trans (read_cell (List.mem_range.mp hi))

def unary_builder (room : Room h C W) (f : ℕ → ℕ) (mass : Size (C*h) f < W) :
    {p : Unary C // (∀ i, (p i).cost ≤ unaryCost h) ∧ runUnary W h p = scatterTable h C f} := by
  let run := fun i : Fin C => unary_program room f mass i.val i.isLt
  refine ⟨fun i => (run i).val,fun i => (run i).property.1,?_⟩
  have ok := fun i => (run i).property.2
  apply tabulate_ext
  intro i hi
  have b := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos h)).mpr hi
  rw [dite_eq_left b]
  refine (ok ⟨_,b⟩ _ (Nat.mod_lt i (Nat.two_pow_pos h))).trans ?_
  simp only [PackedRam.index_split,scatterTable]

def binary_builder (room : Room h C W) (fit : lengthBits 1 l ≤ C*h) :
    {p : Binary C // (∀ i j, (p i j).cost ≤ buildCost h C) ∧
      ∀ D : Instance l, runBinary W h p (initialROM l h C D.input) =
        memory h C l (source l D.op)} := by
  let run := fun i j : Fin C => cell_program room fit i.val j.val i.isLt j.isLt
  refine ⟨fun i j => (run i j).val,fun i j => (run i j).property.1,?_⟩
  have ok := fun i j => (run i j).property.2
  intro D
  unfold runBinary
  let entry := fun v =>
    let q := v/2^h
    let r := q/2^h
    cell (alu h C l) (codeBasis (alu h C l) (reformat 0 1 h C l) (slot l) (source l D.op))
      (r/C) (r%C) (q%2^h) (v%2^h)
  change _ = tabulate (productSize h C) entry
  apply tabulate_ext
  intro v hv
  let q := v/2^h
  let r := q/2^h
  have pos := Nat.two_pow_pos h
  have low : r < C*C := (Nat.div_lt_iff_lt_mul pos).mpr ((Nat.div_lt_iff_lt_mul pos).mpr hv)
  have low' : r/C < C := (Nat.div_lt_iff_lt_mul room.Cpos).mpr low
  have other : r%C < C := Nat.mod_lt _ room.Cpos
  have eq := ok ⟨r/C,low'⟩ ⟨r%C,other⟩ D _ (Nat.mod_lt q pos) _ (Nat.mod_lt v pos)
  have id : index h C (r/C) (r%C) (q%2^h) (v%2^h) = v := by
    unfold index
    simp only [r,q,PackedRam.index_split]
  dsimp only at eq ⊢
  rw [id] at eq
  rw [dite_eq_left (show r/C < C ∧ r%C < C from ⟨low',other⟩)]
  exact eq

structure Fill (C : ℕ) where
  guards : Unary C
  pad : Unary C
  remove : Unary C
  products : Binary C

def Fill.setup (f : Fill C) (W h : ℕ) (s : List ℕ) : ROM :=
  let aux : ROM := fun
    | 0 => runUnary W h f.guards
    | 1 => runUnary W h f.pad
    | 2 => runUnary W h f.remove
    | 4 => s
    | _ => []
  let p := runBinary W h f.products aux
  fun i => if i = 3 then p else aux i

def Fill.Fast (f : Fill C) (h : ℕ) :=
  (∀ i, (f.guards i).cost ≤ unaryCost h) ∧
  (∀ i, (f.pad i).cost ≤ unaryCost h) ∧
  (∀ i, (f.remove i).cost ≤ unaryCost h) ∧
  (∀ i j, (f.products i j).cost ≤ buildCost h C)

def Instance.rom (D : Instance l) (h C : ℕ) :=
  finalROM l h C D.input (memory h C l (source l D.op))

def fill (room : Room h C W) (fit : lengthBits 1 l ≤ C*h) :
    {p : Fill C // p.Fast h ∧ ∀ D : Instance l, p.setup W h D.input = D.rom h C} := by
  obtain ⟨x,a,one⟩ := unary_builder room _ (within room fit 1 1 le_rfl le_rfl mask mass_guard)
  obtain ⟨y,b,two⟩ := unary_builder room _
    (within room fit 0 1 (by decide) le_rfl _ (mass_binary 0 1 (by decide)))
  obtain ⟨z,c,three⟩ := unary_builder room _
    (within room fit 1 0 le_rfl (by decide) _ (mass_binary 1 0 le_rfl))
  obtain ⟨w,e,four⟩ := binary_builder room fit
  refine ⟨⟨x,y,z,w⟩,⟨a,b,c,e⟩,?_⟩
  intro D
  have eq : (fun
    | 0 => runUnary W h x
    | 1 => runUnary W h y
    | 2 => runUnary W h z
    | 4 => D.input
    | _ => []) = initialROM l h C D.input := by
    rw [one,two,three]
    funext i
    rcases i with _|(_|(_|(_|(_|_)))) <;> rfl
  dsimp only [Fill.setup,Instance.rom,finalROM]
  rw [eq,four]
  funext i
  unfold finalROM
  split
  · rfl
  · exact congrFun eq i

end ThinMatmul.WordRAM
