import ThinMatmul.PanelWork
import ThinMatmul.Boundary

/-!
Unconditional thin products. Requesting fewer columns never weakens
the relative product error. Execute the largest permissible panel
after zero extension and project onto the requested columns.
-/
namespace ThinMatmul.Narrow
open Lean.Grind ThinMatmul.Panel
universe u
variable {a b m v t U : Nat} {K : Type u} [CommRing K]

theorem maximal (ht : 0 < t) (pos : 0 < U) (width : m^t ≤ U) :
    ∃ v, 0 < v ∧ m ≤ v ∧ v^t ≤ U ∧ U < (v+1)^t := by
  have large : U < (U+1)^t := by
    change U+1 ≤ _
    simpa using Nat.pow_le_pow_right (Nat.succ_pos U) (show 1 ≤ t from ht)
  obtain ⟨v,ok,top⟩ := Boundary.largest (P := fun i => i^t ≤ U)
    (by rw [Nat.zero_pow ht]; exact Nat.zero_le _) (U+1) (Nat.not_le.mpr large)
  have hi : U < (v+1)^t := Nat.lt_of_not_ge top
  have h : 0 < v := by
    apply Nat.pos_of_ne_zero
    intro z
    rw [z, Nat.zero_add,Nat.one_pow] at hi
    omega
  refine ⟨v,h,?_,ok,hi⟩
  exact Nat.le_of_not_gt (fun e => top (Nat.le_trans (Nat.pow_le_pow_left e t) width))

def pad (v : Nat) (Y : Fin b → Fin m → K) (i : Fin b) (j : Fin v) :=
  if h : j.val < m then Y i ⟨j.val,h⟩ else 0

def output {P : Plan a b v} (F : Fast K P) (h : m ≤ v)
    (X : Fin a → Fin b → K) (Y : Fin b → Fin m → K) :=
  let rows := F.eval X (pad v Y)
  fun i j => rows i (Fin.castLE h j)

theorem correct {P : Plan a b v} (F : Fast K P) (ok : F.Valid) (h : m ≤ v)
    (X : Fin a → Fin b → K) (Y : Fin b → Fin m → K) (i : Fin a) (j : Fin m) :
    output F h X Y i j = ScanCircuit.sumOn (List.finRange b) (fun l => X i l * Y l j) := by
  unfold output
  rw [F.eval_eq ok,P.correct K]
  simp [pad]

/-- One plan at every size and every positive aspect ratio. The saving
is expressed with denominator v+1 > min(a,b)^(1/262144). -/
theorem rectangular (pos : 0 < min a b) (width : m^262144 ≤ min a b) :
    ∃ (v : Nat) (fit : m ≤ v) (P : Plan a b v),
      min a b < (v+1)^262144 ∧
      P.products*(v+1) ≤ a*b*((v+1)+30) ∧
      ∀ (K : Type u) [CommRing K], ∃ F : Fast K P, F.Valid ∧
        F.work ≤ 100000000000*a*b ∧
        ∀ X Y i j, output F fit X Y i j =
          ScanCircuit.sumOn (List.finRange b) (fun l => X i l * Y l j) := by
  obtain ⟨v,hv,fit,size,big⟩ := maximal (t := 262144) (m := m) (by decide) pos width
  obtain ⟨P,price,h⟩ := thin_work (v := v) (a := a) (b := b)
    (Nat.le_trans size (Nat.min_le_left ..)) (Nat.le_trans size (Nat.min_le_right ..)) hv
  refine ⟨v,fit,P,big,?_,?_⟩
  · clear width size big
    apply Nat.le_of_mul_le_mul_right _ hv
    have := Nat.mul_le_mul_right (v+1) price
    have := Nat.mul_le_mul_left (15*a*b) hv
    grind
  · intro L _
    obtain ⟨F,ok,cost,_⟩ := h (K := L)
    exact ⟨F,ok,cost,correct F ok fit⟩

end ThinMatmul.Narrow
