import ThinMatmul.LayerShear
import ThinMatmul.LayerWire

/-!
# Eight blocks implementing the tensor map

There are two signed wiring blocks and six tensor shears. An indexed
factor list supplies equality tests and the maximum local dimension P.
No product of dimensions enters the local fan-in bound.
-/
namespace ThinMatmul.Layer
open Lean.Grind ThinMatmul.SpareCopies
universe u v
variable {K : Type u} [CommRing K] {A : Type v} [CommRing A] [LE A] {P : Nat}

structure Support (l : List (Factor K)) (P : Nat) where
  eq : ∀ a ∈ l, DecidableEq a.idx
  size : ∀ a ∈ l, a.rows.size ≤ P

def Support.tail {a : Factor K} {l : List (Factor K)} (s : Support (a::l) P) : Support l P :=
  ⟨fun b hb => s.eq b (List.mem_cons_of_mem a hb),fun b hb => s.size b (List.mem_cons_of_mem a hb)⟩

def space (h : Nat) : List (Factor K) → Nat
  | [] => 1
  | a::l => (h+1) * a.rows.size * space h l

section Shears
variable (bias : Bias A) (h p : Nat) (r : K) (dir : Bool)

def channel (a : Factor K) [DecidableEq a.idx] (fit : a.rows.size ≤ P) :
    Layer.Axis K (Slots h a.idx) P :=
  if dir then up a.A a.rows fit h p r else down a.A a.rows fit h p r

def shear : (l : List (Factor K)) → Support l P → Full K (cells (h+1) l) A P
  | [], _ => Full.unit
  | a::l, s =>
    letI := s.eq a List.mem_cons_self
    Full.product bias (channel h p r dir a (s.size a List.mem_cons_self)) (shear l s.tail)

theorem shear_run (l : List (Factor K)) (s : Support l P) :
    (shear bias h p r dir l s).toBlock.run =
      axes (if dir then upperAxis h p r else lowerAxis h p r) l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases dir <;> simp only [shear,cells,Full.run_product,channel,ite_true,ite_false,
      Bool.false_eq_true,run_up,run_down,ih,axes,upperAxis,lowerAxis]

theorem shear_steps (l : List (Factor K)) (s : Support l P) :
    (shear bias h p r dir l s).steps.length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [cells,shear,Full.product,List.length_append,List.length_map,List.length_nil,Nat.zero_add,
      List.length_cons,ih]

theorem shear_bits (l : List (Factor K)) (s : Support l P) :
    (shear bias h p r dir l s).digits.length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [shear,Full.product,List.length_cons,ih]

theorem shear_space (l : List (Factor K)) (s : Support l P) :
    (shear bias h p r dir l s).rows.length = space h l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases dir <;> simp only [cells,shear,Full.rows_product,channel,ite_true,ite_false,
      Bool.false_eq_true,up,down,Schedule.size_pair,Schedule.size_fin,ih,space]

end Shears

variable (bias : Bias A) (h : Nat) (r : K) (l : List (Factor K)) (s : Support l P)

def matchingBlocks (p : Nat) : Program K (cells (h+1) l) A P :=
  [Wire.block bias (Wire.swaps h p l),
   (shear bias h p r true l s).toBlock,
   (shear bias h p r false l s).toBlock,
   (shear bias h p r true l s).toBlock]

def blocks : Program K (cells (h+1) l) A P :=
  matchingBlocks bias h r l s 0 ++ matchingBlocks bias h r l s 1

theorem run_matching (p : Nat) :
    Program.run (matchingBlocks bias h r l s p) = SpareCopies.round h p r l := by
  funext v
  simp only [matchingBlocks,Program.run_cons,Wire.run_block,Wire.swaps_eq,shear_run,
    Bool.false_eq_true,ite_false,ite_true]
  rfl

theorem run_blocks : Program.run (blocks bias h r l s) = layers h r l := by
  funext v
  rw [blocks,Program.run_append,run_matching,run_matching]
  rfl

theorem run_active (v : Vec K (cells h l)) :
    Wire.eval (Wire.crop h l)
      (Program.run (blocks bias h 1 l s) (Wire.eval (Wire.pads h l) v)) =
    axes (active h) l v := by
  rw [run_blocks, Wire.pads_eq, tensor_factor, Wire.crop_pad]

theorem run_copy (v : Vec K (cells h l)) (j : addresses h (digits l)) :
    readCopy h l j (Wire.eval (Wire.crop h l)
      (Program.run (blocks bias h 1 l s) (Wire.eval (Wire.pads h l) v))) =
    tensor l (readCopy h l j v) := by
  rw [run_active,active_copy]

theorem blocks_length : (blocks bias h r l s).length = 8 := rfl

theorem blocks_depth : (Program.steps (blocks bias h r l s)).length = 6*l.length + 2 := by
  simp only [Program.steps,blocks,matchingBlocks,List.flatMap_append,List.flatMap_cons,
    List.flatMap_nil,List.length_append,List.length_nil,shear_steps]
  have wire (p : Nat) : (Wire.block (P := P) bias (Wire.swaps h p l)).steps.length = 1 := rfl
  rw [wire,wire]
  omega

theorem blocks_size (z : Block K (cells (h+1) l) A P) (hz : z ∈ blocks bias h r l s) :
    z.digits.length ≤ max 1 l.length ∧ z.rows.length ≤ space h l := by
  have one (p : Nat) (m : Block K (cells (h+1) l) A P)
      (hm : m ∈ matchingBlocks bias h r l s p) :
      m.digits.length ≤ max 1 l.length ∧ m.rows.length ≤ space h l := by
    simp only [matchingBlocks,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with e | e | e | e <;> subst m
    · exact ⟨Nat.le_max_left _ _,Nat.zero_le _⟩
    all_goals rw [shear_bits,shear_space]; exact ⟨Nat.le_max_right _ _,Nat.le_refl _⟩
  rcases List.mem_append.mp hz with h | h
  · exact one 0 z h
  · exact one 1 z h

end ThinMatmul.Layer
