import RouteRanked
import RouteHeight
import RouteHeld
namespace ThinMatmul.IntegralAlgebra.VectorBranch.Routed
open MultiTensor (Tensor Restriction delta)
open PackedHistory (Batch Rank Active)
open PackedRestriction (Siblings)
open PackedBranch PackedBranch.Parallel
noncomputable section
open Classical
variable {m P B l d s I Q V U W n a b c r : ℕ} {hm : 0 < m}
  {t : Batch} {j : Job} {R : Type}


open ReaderSwap (p Digit rounded mult width)
variable {e : Bool} {k w : ℕ}

theorem once {X Y : Type} [Fintype X] [Fintype Y] {F : Y → X → K hm}
    (small : Fintype.card X ≤ P) (count : Fintype.card Y ≤ Fintype.card X)
    (h : ∀ y x, Bound (2^B) (F y x)) : Small hm P B 1 F := by
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le count
  exact ⟨Circuit.dense j j.injective Finset.univ.toList (Finset.nodup_toList _)
    (by simp) (by simpa using count.trans small) h,le_rfl⟩

abbrev Old (e : Bool) (k w L : ℕ) := Fin L × Digit e k × Fin w
abbrev New (e : Bool) (k w : ℕ) (L : Bool → ℕ) :=
  Σ q, Fin (L q) × Mark e q k (rounded e k w)

theorem old_card (n : ℕ) :
    Fintype.card (Old e k w n) = n*capacity e k w := by
  simp only [Old,Digit,Fintype.card_prod,Fintype.card_sigma,Fintype.card_fin,Fintype.sum_bool]
  simp only [ReaderSwap.width,ite_true,Bool.false_eq_true,ite_false,capacity]
  rw [Nat.add_comm,ReaderSwap.sizes]
  ac_rfl

theorem new_card (hk : 0 < k) (L : Bool → ℕ)
    (size : (p e k + 1)*L false + L true = p e k*n) :
    Fintype.card (New e k w L) ≤ Fintype.card (Old e k w n) := by
  have h (q : Bool) : ReaderSwap.width e q k * ReaderSwap.next e q k (rounded e k w) =
      (k+1)*rounded e k w*mult e q k := ReaderSwap.proportion (ReaderSwap.round_divides ..)
  rw [old_card]
  simp only [New,Mark,Fintype.card_prod,Fintype.card_sigma,Fintype.card_fin,Fintype.sum_bool,h,
    mult,ite_true,Bool.false_eq_true,ite_false]
  calc
    _ = ((p e k+1)*L false + L true)*(k+1)*rounded e k w := by ring
    _ = n*capacity e k (rounded e k w) := by rw [size,capacity]; ring
    _ ≤ n*capacity e k w := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (ReaderSwap.round_loss hk e w).1)

def Fits (P B : ℕ) (z : Method (K hm) j) (w : ℕ) :=
  Heights B z w ∧ (j.b+j.r+j.a)*capacity z.second z.n w ≤ P

theorem one (z : Method (K hm) j) (fit : Fits P B z w) :
    Joint P B 1 (z.split.routed z.pos w).step := by
  have size : p z.second z.n*j.r = j.b+j.c+j.a := by rw [z.count,j.size]
  refine ⟨fun q => ?_,?_,?_⟩
  · refine ⟨(Circuit.route hm P B (id : Fin (j.a+1) × Unit → _) Function.injective_id).eq ?_,by
      exact Nat.zero_le _⟩
    intro i k
    exact (same_delta i k).trans (z.split.wired_left z.pos w q i k).symm
  · let L := fun q : Bool => if q then j.c+j.a else j.b
    apply once (X:=Old z.second z.n w (j.b+j.r)) (Y:=New z.second z.n w L)
    · rw [old_card]
      exact (Nat.mul_le_mul_right _ (Nat.le_add_right _ j.a)).trans fit.2
    · apply new_card z.pos
      simp only [L,ite_true,Bool.false_eq_true,ite_false]
      rw [Nat.mul_add _ j.b,size]
      ring
    · exact fun y x => (fit.1 y.1).1 y.2 x
  · let L := fun q : Bool => if q then j.c else j.b+j.a
    apply once (X:=Old z.second z.n w (j.b+j.r+j.a)) (Y:=New z.second z.n w L)
    · rw [old_card]
      exact fit.2
    · apply new_card z.pos
      simp only [L,ite_true,Bool.false_eq_true,ite_false]
      rw [Nat.mul_add _ (j.b+j.r) j.a,Nat.mul_add _ j.b j.r,size]
      ring
    · exact fun y x => (fit.1 y.1).2 y.2 x

end
end ThinMatmul.IntegralAlgebra.VectorBranch.Routed
