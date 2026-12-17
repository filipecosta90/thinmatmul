import StraightMapMerge
import IntegralPlain

namespace ThinMatmul.IntegralPlain.Source
open SmoothOrders Population SingleRun IntegralList IntegralAlgebra
open GroupedRect.Combine GroupedCopies IntegerGates
section
variable {I x y z n m u v : ℕ} {B : Budget}
local instance : DecidableEq (Target I x y z).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))

def code (S : Source B I x y z m) (c : ℤ) (C : Batch S.list u v) :
    Batch (S.piece c).list u v := BatchBuilder.project (tower m).D C

def Good (S : Source B I x y z m) (C : Batch S.list u v) :=
  CoordinateBatchHeight.Heights (tower m).D C B.leftBits B.rightBits B.outputBits ∧
  C.first.cost ≤ B.first u v ∧ C.right.cost ≤ B.right ∧ C.decode.cost ≤ B.decode

private theorem widen {R : Type} {gs : List (Transpose.Gate ℤ R)} {s t : ℕ}
    (h : Bounded gs s) (le : s ≤ t) : Bounded gs t :=
  fun c i hi => (h c i hi).trans (Nat.pow_le_pow_right (by decide) le)

theorem code_spec (S : Source B I x y z m) (c : ℤ) (C : Batch S.list u v)
    (hm : 0 < m) (size : m ≤ dim n) (ok : S.Good C) :
    let E := code S c C
    Heights E (B.leftBits+dim n) (B.rightBits+dim n) (decodeBits n B) ∧
      E.first.cost ≤ firstCost n B u v ∧ E.right.cost ≤ rightCost n B ∧
      E.decode.cost ≤ decodeCost n B I x z := by
  obtain ⟨hp,h₁,h₂,h₃⟩ := ok
  obtain ⟨hc,l,r,o⟩ := BatchBuilder.project_spec (tower m).D C
    (tower_product m) (tower_one m) hp
  have small := (rank_bound hm).trans size
  have sq := Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left small 2)
  refine ⟨⟨widen hc.1 (Nat.add_le_add_left small _),
    widen hc.2.1 (Nat.add_le_add_left small _),
    widen hc.2.2 ((Nat.add_le_add_left small _).trans (le_max_left ..))⟩,
    l.trans (Nat.mul_le_mul h₁ sq),r.trans (Nat.mul_le_mul h₂ sq),o.trans ?_⟩
  exact Nat.mul_le_mul (Nat.add_le_add_right (Nat.add_le_add h₃ S.terms) _)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small 3))

variable {J : Type} (m : J → ℕ) (S : ∀ j, Source B I x y z (m j))
    (c : J → ℤ) (C : ∀ j, Batch (S j).list u v) (l : List J)

def fuse : Batch (merge (l.map (fun j => (S j).piece (c j)))) u v :=
  BatchBuilder.plainMap (fun j => (S j).piece (c j))
    (fun j => (S j).code (c j) (C j)) l

variable (size : ∀ j, 0 < m j ∧ m j ≤ dim n)
    (small : ∀ j, (c j).natAbs ≤ 2^bezoutBits n B)
    (good : ∀ j, (S j).Good (C j))

include size small good in
theorem fuse_spec :
    let E := fuse m S c C l
    Plain E.first.gates ∧ Plain E.right.gates ∧ Plain E.decode.gates ∧
    E.first.cost ≤ (2*(B.leftBits+dim n)+2) *
      (l.length * firstCost n B u v + (l.length+1)*(u*v*(I*(x*y)))) ∧
    E.right.cost ≤ (2*(B.rightBits+dim n)+2) *
      (l.length * rightCost n B + (l.length+1)*(I*(y*z))) ∧
    E.decode.cost ≤ (2*decodeBits n B+2) *
      (l.length * decodeCost n B I x z + l.length*(4*(I*(x*z)))) :=
  BatchBuilder.plainMap_spec (fun j => (S j).piece (c j))
    (fun j => (S j).code (c j) (C j)) l
    (firstCost n B u v) (rightCost n B) (decodeCost n B I x z)
    (B.leftBits+dim n) (B.rightBits+dim n) (decodeBits n B)
    (fun j _ => (small j).trans (Nat.pow_le_pow_right (by decide) (le_max_right ..)))
    (fun j _ => (S j).code_spec _ _ (size j).1 (size j).2 (good j))

open Straight

def firstCode := Emit.lower (fuse m S c C l).first
def rightCode := Emit.lower (fuse m S c C l).right
def decodeCode := Emit.lower (fuse m S c C l).decode

include size small good in
theorem signed :
    let E := fuse m S c C l
    let X := firstCode m S c C l
    let Y := rightCode m S c C l
    let Z := decodeCode m S c C l
    X.eval = E.first.eval ∧ Y.eval = E.right.eval ∧ Z.eval = E.decode.eval ∧
    X.gates.length ≤ (2*(B.leftBits+dim n)+2) *
      (l.length * firstCost n B u v + (l.length+1)*(u*v*(I*(x*y)))) ∧
    Y.gates.length ≤ (2*(B.rightBits+dim n)+2) *
      (l.length * rightCost n B + (l.length+1)*(I*(y*z))) ∧
    Z.gates.length ≤ (2*decodeBits n B+2) *
      (l.length * decodeCost n B I x z + l.length*(4*(I*(x*z)))) := by
  obtain ⟨h₁,h₂,h₃,l₁,l₂,l₃⟩ := fuse_spec m S c C l size small good
  obtain ⟨q₁,e₁⟩ := Emit.lower_spec (fuse m S c C l).first h₁
  obtain ⟨q₂,e₂⟩ := Emit.lower_spec (fuse m S c C l).right h₂
  obtain ⟨q₃,e₃⟩ := Emit.lower_spec (fuse m S c C l).decode h₃
  exact ⟨e₁,e₂,e₃,q₁.le.trans l₁,q₂.le.trans l₂,q₃.le.trans l₃⟩

end
end ThinMatmul.IntegralPlain.Source
