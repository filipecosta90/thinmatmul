import ThinMatmul.WindowShear

/-!
# Parallel window factors

Use one reserved digit for each root. There are two signed swaps and
six layers of shears, independent of the number of labels or roots.
The powers in the shears are extracted on one part at a time.
-/
namespace ThinMatmul.WindowShear
open Lean.Grind ThinMatmul.SpareCopies
open ThinMatmul.Layer (Bias Full Step Program Wire)
universe u v
variable {K : Type u} [CommRing K] {A : Type v} [CommRing A] [LE A] {P : Nat}

abbrev factors (l : List (Root K P)) := l.map Root.factor
abbrev Cells (h : Nat) (l : List (Root K P)) := cells h (factors l)

variable (bias : Bias A) (h : Nat) (l : List (Root K P))

section Shears
variable (p : Nat) (r : K) (dir : Bool)

def shear : (l : List (Root K P)) → Full K (Cells (h+1) l) A P
  | [] => Full.unit
  | a::l => Full.product bias (a.axis h p r dir) (shear l)

theorem shear_run :
    (shear bias h p r dir l).toBlock.run =
      axes (if dir then upperAxis h p r else lowerAxis h p r) (factors l) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (Full.product bias (a.axis h p r dir) (shear bias h p r dir l)).toBlock.run =
      kron ((if dir then upperAxis h p r else lowerAxis h p r) a.factor) _
    rw [Full.run_product, Root.axis_eval, ih]

theorem shear_steps : (shear bias h p r dir l).steps.length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change ((shear bias h p r dir l).steps.map (Full.inner (S := Slots h a.factor.idx)) ++
      [Full.outer (a.axis h p r dir).step]).length = l.length+1
    rw [List.length_append,List.length_map,ih]; rfl

theorem shear_bits : (shear bias h p r dir l).digits.length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [shear,Full.product,List.length_cons,ih]

theorem shear_space :
    (shear bias h p r dir l).rows.length = Layer.space h (factors l) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (Full.product bias (a.axis h p r dir) (shear bias h p r dir l)).rows.length =
      (h+1)*a.schedule.size*Layer.space h (factors l)
    rw [Full.rows_product,ih]
    change ((Schedule.fin (h+1)).pair a.schedule).size * _ = _
    rw [Schedule.size_pair,Schedule.size_fin]

end Shears

def matchingBlocks (p : Nat) : Program K (Cells (h+1) l) A P :=
  [Wire.block bias (Wire.swaps h p (factors l)),
   (shear bias h p 1 true l).toBlock,
   (shear bias h p 1 false l).toBlock,
   (shear bias h p 1 true l).toBlock]

def blocks : Program K (Cells (h+1) l) A P :=
  matchingBlocks bias h l 0 ++ matchingBlocks bias h l 1

theorem run_matching (p : Nat) :
    Program.run (matchingBlocks bias h l p) = SpareCopies.round h p 1 (factors l) := by
  funext v
  simp only [matchingBlocks,Program.run_cons,Wire.run_block,Wire.swaps_eq,shear_run,
    Bool.false_eq_true,ite_false,ite_true]
  rfl

theorem run_blocks : Program.run (blocks bias h l) = layers h 1 (factors l) := by
  funext v
  rw [blocks,Program.run_append,run_matching,run_matching]
  rfl

/-- Each reserved copy computes its own tensor product. Padded
copies are zero again when the eight blocks have finished. -/
theorem copies (v : Vec K (Cells h l)) :
    let f := factors l
    let y := Program.run (blocks bias h l) (Wire.eval (Wire.pads h f) v)
    (∀ j, readCopy (h+1) f (widen h (digits f) j) y = tensor f (readCopy h f j v)) ∧
    (∀ j, spare h (digits f) j → readCopy (h+1) f j y = (fun _ => 0)) := by
  dsimp only
  rw [run_blocks,Wire.pads_eq]
  exact independent_copies _ _

def execute (v : Vec K (Cells h l)) : Vec K (Cells h l) :=
  Wire.eval (Wire.crop h (factors l))
    (Program.run (blocks bias h l) (Wire.eval (Wire.pads h (factors l)) v))

theorem run_active (v : Vec K (Cells h l)) :
    execute bias h l v = axes (active h) (factors l) v := by
  rw [execute,run_blocks,Wire.pads_eq,tensor_factor,Wire.crop_pad]

/-- One root in the original coordinates. No condition is imposed
on the values at the other labels. -/
theorem one_root (a : Root K P) (v : Fin h × Sigma a.I → K)
    (j : Fin h) (x : a.X) (i : a.I x) :
    execute bias h [a] (fun z => v z.1) ((j,⟨x,i⟩),()) =
      (a.matrix x).f (fun k => v (j,⟨x,k⟩)) i := by
  rw [run_active]
  rfl

theorem blocks_length : (blocks bias h l).length = 8 := rfl

theorem blocks_depth : (Program.steps (blocks bias h l)).length = 6*l.length + 2 := by
  simp only [Program.steps,blocks,matchingBlocks,List.flatMap_append,List.flatMap_cons,
    List.flatMap_nil,List.length_append,List.length_nil,shear_steps]
  have wire (p : Nat) :
      (Wire.block (P := P) bias (Wire.swaps h p (factors l))).steps.length = 1 := rfl
  rw [wire,wire]
  omega

theorem blocks_size (z : Layer.Block K (Cells (h+1) l) A P) (hz : z ∈ blocks bias h l) :
    z.digits.length ≤ max 1 l.length ∧ z.rows.length ≤ Layer.space h (factors l) := by
  have one (p : Nat) (m : Layer.Block K (Cells (h+1) l) A P)
      (hm : m ∈ matchingBlocks bias h l p) :
      m.digits.length ≤ max 1 l.length ∧ m.rows.length ≤ Layer.space h (factors l) := by
    simp only [matchingBlocks,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with e | e | e | e <;> subst m
    · exact ⟨Nat.le_max_left _ _,Nat.zero_le _⟩
    all_goals rw [shear_bits,shear_space]; exact ⟨Nat.le_max_right _ _,Nat.le_refl _⟩
  rcases List.mem_append.mp hz with hz | hz
  · exact one 0 z hz
  · exact one 1 z hz

end ThinMatmul.WindowShear
