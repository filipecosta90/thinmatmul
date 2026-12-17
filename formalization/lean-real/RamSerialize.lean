import RamChip
/-! The builder returns first-order arithmetic code. Freezing the
selector functions to finite vectors ensures that table instructions
are emitted once before the loops over the arguments begin. -/
namespace ThinMatmul.WordRAM
variable {C h W : ℕ} {A : Type} [AddCommGroup A] {l : List (Digit A)}

structure Image (C : ℕ) where
  correction : Vector Code C
  padding : Vector Code C
  removal : Vector Code C
  basis : Vector (Vector Code C) C
  put : Code
  get : Code
  plus : Code
  minus : Code
  product : Code

def Chip.freeze (p : Chip C) : Image C where
  correction := Vector.ofFn p.init.guards
  padding := Vector.ofFn p.init.pad
  removal := Vector.ofFn p.init.remove
  basis := Vector.ofFn fun i => Vector.ofFn (p.init.products i)
  put := p.pad
  get := p.remove
  plus := p.add false
  minus := p.add true
  product := p.mul

def Image.chip (v : Image C) : Chip C :=
  ⟨⟨fun i => v.correction[i.val],fun i => v.padding[i.val],fun i => v.removal[i.val],
    fun i j => v.basis[i.val][j.val]⟩,v.put,v.get,fun b => if b then v.minus else v.plus,v.product⟩

theorem chip_freeze (p : Chip C) : p.freeze.chip = p := by
  have eq : (fun b : Bool => if b then p.add true else p.add false) = p.add := by
    funext b;cases b <;> rfl
  simp only [Image.chip,Chip.freeze,Vector.getElem_ofFn,eq]

def image (room : Room h C W) (fit : lengthBits 1 l ≤ C*h) (valid : Valid l) : Image C :=
  (assemble room fit valid).val.freeze

theorem image_ok (room : Room h C W) (fit : lengthBits 1 l ≤ C*h) (valid : Valid l) :
    (image room fit valid).chip.Small h ∧ (image room fit valid).chip.Correct W h l := by
  rw [image,chip_freeze]
  exact (assemble room fit valid).property

def Image.size (v : Image C) :=
  let p := v.chip
  (∑ i, (p.init.guards i).cost) + (∑ i, (p.init.pad i).cost) +
    (∑ i, (p.init.remove i).cost) + (∑ i, ∑ j, (p.init.products i j).cost) +
    p.pad.cost + p.remove.cost + (p.add false).cost + (p.add true).cost + p.mul.cost

theorem Image.size_bound (v : Image C) (fast : v.chip.Small h) :
    v.size ≤ setupCost h C + 5*unitCost C := by
  let p := v.chip
  have un (f : Unary C) : (∑ i, (f i).cost) ≤ unaryTime h f := by
    exact Finset.sum_le_sum fun i _ => (Nat.le_add_right _ 16).trans
      (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos h))
  have bins : (∑ i, ∑ j, (p.init.products i j).cost) ≤ binaryTime h p.init.products :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (Nat.le_add_right _ 16).trans
      (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
  have stage := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (un p.init.guards)
    (un p.init.pad)) (un p.init.remove)) bins).trans fast.1
  have a : p.pad.cost ≤ unitCost C := fast.2.1
  have b : p.remove.cost ≤ unitCost C := fast.2.2.1
  have c : (p.add false).cost ≤ unitCost C := fast.2.2.2.1 _
  have d : (p.add true).cost ≤ unitCost C := fast.2.2.2.1 _
  have e : p.mul.cost ≤ unitCost C := fast.2.2.2.2
  unfold Image.size
  dsimp only
  unfold p at *
  omega

end ThinMatmul.WordRAM
