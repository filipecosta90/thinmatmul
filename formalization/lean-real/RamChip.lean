import RamFill
import Mathlib.Algebra.BigOperators.Fin

/-! One program for a coordinate layout. It evaluates over every supplied
multiplication law on the additive group. The preprocessing time sums the
costs of the actual table-building programs over the entire address range. -/
namespace ThinMatmul.WordRAM
open PackedRam (width width_bounds lanes lane_bits blocks blocks_bounds blocks_min)
open Finset (range)

variable {A B : Type} {s t n m N h u v C : ℕ}

variable {X : Type} [AddCommGroup A] {l : List (Digit A)} {W : ℕ}
    {R : X → ROM} {x y : X → ℕ}


def unaryTime (h : ℕ) (p : Unary C) := ∑ i, 2^h*((p i).cost+16)
def binaryTime (h : ℕ) (p : Binary C) := ∑ i, ∑ j, 2^(2*h)*((p i j).cost+16)
def Fill.time (f : Fill C) (h : ℕ) :=
  unaryTime h f.guards + unaryTime h f.pad + unaryTime h f.remove + binaryTime h f.products
def setupCost (h C : ℕ) :=
  3*(C*(2^h*(unaryCost h+16))) + C*(C*(2^(2*h)*(buildCost h C+16)))

theorem Fill.Fast.time_le {f : Fill C} (ok : f.Fast h) : f.time h ≤ setupCost h C := by
  have up (p : Unary C) (hp : ∀ i, (p i).cost ≤ unaryCost h) :
      unaryTime h p ≤ C*(2^h*(unaryCost h+16)) := by
    have eq : C*(2^h*(unaryCost h+16)) = ∑ _ : Fin C, 2^h*(unaryCost h+16) := by simp
    rw [eq]
    exact Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_left _ (Nat.add_le_add_right (hp i) _))
  have bp : binaryTime h f.products ≤ C*(C*(2^(2*h)*(buildCost h C+16))) := by
    have eq : C*(C*(2^(2*h)*(buildCost h C+16))) =
        ∑ _ : Fin C, ∑ _ : Fin C, 2^(2*h)*(buildCost h C+16) := by simp
    rw [eq]
    exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
      Nat.mul_le_mul_left _ (Nat.add_le_add_right (ok.2.2.2 i j) _)))
  have a := up _ ok.1
  have b := up _ ok.2.1
  have c := up _ ok.2.2.1
  unfold Fill.time setupCost;omega

structure Chip (C : ℕ) where
  init : Fill C
  pad : Code
  remove : Code
  add : Bool → Code
  mul : Code

def unitCost (C : ℕ) := productCost C + gateCost C + (1+C*10) + 12

def Chip.Small (p : Chip C) (h : ℕ) : Prop :=
  p.init.time h ≤ setupCost h C ∧ p.pad.cost ≤ unitCost C ∧ p.remove.cost ≤ unitCost C ∧
  (∀ b, (p.add b).cost ≤ unitCost C) ∧ p.mul.cost ≤ unitCost C

def Chip.Correct (p : Chip C) (W h : ℕ) (l : List (Digit A)) :=
  ∀ D : Instance l,
  let R := p.init.setup W h D.input
  (∀ x, p.pad.eval W R (load 0 x l) 0 = load 1 x l) ∧
  (∀ x, p.remove.eval W R (load 1 x l) 0 = load 0 x l) ∧
  (∀ (b : Bool) x y, (p.add b).eval W R (load 1 x l) (load 1 y l) =
    load 1 (if b then x-y else x+y) l) ∧
  (∀ x y, p.mul.eval W R (load 1 x l) (load 1 y l) = load 1 (D.op x y) l)

/-- Neither the chosen instruction list nor its time bound depends on
the structure constants of the input multiplication law. -/
def assemble (room : Room h C W) (fit : lengthBits 1 l ≤ C*h) (valid : Valid l) :
    {p : Chip C // p.Small h ∧ p.Correct W h l} := by
  obtain ⟨F,cost,setup⟩ := fill room fit
  let T := Instance l × A × A
  let reg := fun z : T => z.1.rom h C
  let x := fun z : T => z.2.1
  let y := fun z : T => z.2.2
  let R := fun z : Instance l × A => z.1.rom h C
  have fast (i j : ℕ) (hi : lengthBits i l ≤ lengthBits 1 l)
      (hj : lengthBits j l ≤ lengthBits 1 l) (d : ℕ) (hd : d < W)
      (table : ∀ z, R z d = reformat i j h C l) :
      Realizes W R (fun z => load i z.2 l) (fun _ => 0) (fun z => load j z.2 l) (1+C*10) := by
    exact Realizes.transform room fit i j d hd table hi hj
      (Realizes.left (fun z => ((load_bound i z.2 l).trans_le
        (Nat.pow_le_pow_right (by decide) (hi.trans fit))).trans room.cap))
  obtain ⟨u,a,b⟩ := fast 0 1 (compact_bits _) le_rfl 1 (by have := room.tiny;omega) (fun _ => rfl)
  obtain ⟨v,c,d⟩ := fast 1 0 le_rfl (compact_bits _) 2 (by have := room.tiny;omega) (fun _ => rfl)
  have e (g : Bool) : Realizes W reg (fun z => load 1 (x z) l) (fun z => load 1 (y z) l)
      (fun z => load 1 (if g then x z-y z else x z+y z) l) (gateCost C) :=
    (Realizes.raw_alu room fit (R:=reg) (fun _ => rfl) g _ _
      (fun a => packed_lt fit (x a)) (fun a => packed_lt fit (y a))).eq
        (fun _ => alu_ok l fit ..)
  let plus : Bool → Code := fun g => (e g).body
  have ok := fun g => (e g).size
  have correct := fun g => (e g).spec
  obtain ⟨mul,out,eq⟩ := Realizes.multiplyWords room fit (R:=reg) (fun _ => rfl)
    (fun z => z.1.op) (fun z => source l z.1.op) (fun _ _ _ => rfl) (fun _ => rfl) valid x y
  refine ⟨⟨F,u,v,plus,mul⟩,⟨cost.time_le,?_,?_,?_,?_⟩,?_⟩
  · exact a.trans (by unfold unitCost;omega)
  · exact c.trans (by unfold unitCost;omega)
  · exact fun g => (ok g).trans (by unfold unitCost;omega)
  · exact out.trans (by unfold unitCost;omega)
  intro D
  dsimp only
  rw [setup]
  exact ⟨fun q => b (D,q),fun q => d (D,q),fun g i j => correct g (D,i,j),fun i j => eq (D,i,j)⟩

theorem compile (room : Room h C W) (fit : lengthBits 1 l ≤ C*h) (valid : Valid l) :
    ∃ p : Chip C, p.Small h ∧ p.Correct W h l :=
  ⟨(assemble room fit valid).val, (assemble room fit valid).property⟩

end ThinMatmul.WordRAM
