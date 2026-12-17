import ThinMatmul.LayerTensor
import ThinMatmul.LayerEmbedding

/-!
# Arbitrary sequences of tensor maps and coordinate changes

An instruction either routes individual coordinates or applies a tensor
to independent copies after reading its selected coordinates. The live
tensor cells and their padded copies can have different physical layouts
at successive instructions. The high-level semantics mention only the
unmodified factor maps.
-/
namespace ThinMatmul.Layer
open Lean.Grind ThinMatmul.SpareCopies
universe u v
variable {K : Type u} [CommRing K] {A : Type v} [CommRing A] [LE A]
variable {S : Type} {P : Nat}

structure Job (K : Type u) [CommRing K] (S : Type) (P : Nat) where
  h : Nat
  factors : List (Factor K)
  data : Support factors P
  location : Layout (cells (h+1) factors) S
  load : Wire K S (cells h factors)
  save : Wire K (cells h factors) S

namespace Job
variable (j : Job K S P) (bias : Bias A)

/-- Unpadded semantics. Each address of j.h choices per factor
receives its own application of the stated tensor product. -/
def apply (v : S → K) : S → K :=
  Wire.eval j.save (axes (active j.h) j.factors (Wire.eval j.load v))

theorem independent (v : S → K) (q : addresses j.h (digits j.factors)) :
    readCopy j.h j.factors q (axes (active j.h) j.factors (Wire.eval j.load v)) =
      tensor j.factors (readCopy j.h j.factors q (Wire.eval j.load v)) :=
  active_copy _ _ _

def input := j.location.inject (Wire.compose (Wire.pads j.h j.factors) j.load)
def output := j.location.extract (Wire.compose j.save (Wire.crop j.h j.factors))

def program : Program K S A P :=
  Wire.block bias j.input ::
    ((blocks bias j.h 1 j.factors j.data).map j.location.lift ++ [Wire.block bias j.output])

theorem run : Program.run (j.program bias) = j.apply := by
  funext v
  rw [program, Program.run_cons, Program.run_append, Program.run_cons,
    Wire.run_block, Wire.run_block, output, Layout.eval_extract, Layout.run_program,
    input, Layout.eval_inject, Wire.eval_compose, Wire.eval_compose, run_active]
  rfl

theorem length : (j.program bias).length = 10 := by
  simp only [program, List.length_cons, List.length_append, List.length_map,
    blocks_length, List.length_nil]

theorem depth : (Program.steps (j.program bias)).length = 6*j.factors.length+4 := by
  have append (x y : Program K S A P) :
      (Program.steps (x++y)).length =
        (Program.steps x).length + (Program.steps y).length := by
    rw [Program.steps, List.flatMap_append,List.length_append]; rfl
  have one (w : Wire K S S) : (Program.steps [Wire.block (P := P) bias w]).length = 1 := rfl
  change (Program.steps ([Wire.block (P := P) bias j.input] ++
    ((blocks bias j.h 1 j.factors j.data).map j.location.lift ++ [Wire.block bias j.output]))).length = _
  rw [append,append,one,one,Layout.depth,blocks_depth]
  omega

theorem bounds (z : Block K S A P) (hz : z ∈ j.program bias) :
    z.digits.length ≤ max 1 j.factors.length ∧ z.rows.length ≤ space j.h j.factors := by
  simp only [program,List.mem_cons,List.mem_append,List.mem_map,List.not_mem_nil,or_false] at hz
  rcases hz with e | ⟨b,hb,e⟩ | e
  · subst z; exact ⟨Nat.le_max_left _ _,Nat.zero_le _⟩
  · subst z
    have ok := blocks_size bias j.h 1 j.factors j.data _ hb
    exact ⟨ok.1, Nat.le_trans (Nat.le_of_eq (List.length_map (as := b.rows) j.location.put)) ok.2⟩
  · subst z; exact ⟨Nat.le_max_left _ _,Nat.zero_le _⟩

end Job

inductive Action (K : Type u) [CommRing K] (S : Type) (P : Nat) where
  | route (w : Wire K S S)
  | tensor (j : Job K S P)

namespace Action

def apply : Action K S P → (S → K) → S → K
  | .route w => Wire.eval w
  | .tensor j => j.apply

def width : Action K S P → Nat
  | .route _ => 0
  | .tensor j => j.factors.length

def slots : Action K S P → Nat
  | .route _ => 0
  | .tensor j => space j.h j.factors

variable (bias : Bias A)

def program : Action K S P → Program K S A P
  | .route w => [Wire.block bias w]
  | .tensor j => j.program bias

theorem correct (a : Action K S P) : Program.run (program bias a) = a.apply := by
  cases a with
  | tensor j => exact j.run bias
  | route w =>
    funext v
    rw [program, Program.run_cons, Wire.run_block]
    rfl

theorem length (a : Action K S P) : (program bias a).length ≤ 10 := by
  cases a with
  | tensor j => exact Nat.le_of_eq (j.length bias)
  | route w => exact show 1 ≤ 10 by decide

theorem depth (a : Action K S P) : (Program.steps (program bias a)).length ≤ 6*a.width + 4 := by
  cases a with
  | tensor j => exact Nat.le_of_eq (j.depth bias)
  | route w => exact show 1 ≤ 6*0+4 by decide

theorem bounds (a : Action K S P) (z : Block K S A P) (hz : z ∈ program bias a) :
    z.digits.length ≤ max 1 a.width ∧ z.rows.length ≤ a.slots := by
  cases a with
  | tensor j => exact j.bounds bias z hz
  | route w =>
    obtain rfl := List.mem_singleton.mp hz
    exact ⟨Nat.le_max_left _ _,Nat.zero_le _⟩

end Action

namespace Sequence
variable (bias : Bias A) (l : List (Action K S P))

def apply (v : S → K) := l.foldl (fun x a => a.apply x) v

def program := l.flatMap (Action.program bias)

theorem correct : Program.run (program bias l) = apply l := by
  funext v
  induction l generalizing v with
  | nil => rfl
  | cons a l ih =>
    rw [program, List.flatMap_cons, Program.run_append, Action.correct]
    exact ih _

theorem length : (program bias l).length ≤ 10*l.length := by
  induction l with
  | nil => simp [program]
  | cons a l ih =>
    rw [program,List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact Nat.add_le_add ih (Action.length bias a)

theorem depth (L : Nat) (width : ∀ a ∈ l, a.width ≤ L) :
    (Program.steps (program bias l)).length ≤ (6*L+4)*l.length := by
  induction l with
  | nil => simp [Program.steps,program]
  | cons a l ih =>
    have tail := ih (fun b hb => width b (List.mem_cons_of_mem _ hb))
    have head := Action.depth bias a
    have up := width a List.mem_cons_self
    rw [program,List.flatMap_cons,Program.steps,List.flatMap_append,List.length_append,
      List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact Nat.add_le_add tail (Nat.le_trans head (by omega))

theorem bounds {L M : Nat} (width : ∀ a ∈ l, a.width ≤ L) (slots : ∀ a ∈ l, a.slots ≤ M)
    (z : Block K S A P) (hz : z ∈ program bias l) :
    z.digits.length ≤ max 1 L ∧ z.rows.length ≤ M := by
  obtain ⟨a,ha,hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨bits,size⟩ := Action.bounds bias a z hz
  have limit := width a ha
  exact ⟨by omega,Nat.le_trans size (slots a ha)⟩

end Sequence
end ThinMatmul.Layer
