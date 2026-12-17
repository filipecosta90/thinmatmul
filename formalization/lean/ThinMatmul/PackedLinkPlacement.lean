import ThinMatmul.PackedLinkClasses

/-!
Restrict to the actual class on each observed root, insert the
convolution position and filter the residue copies. The coefficients
within each class are arbitrary. Every surviving position recovers
the history and both incoming reader indices.
-/
namespace ThinMatmul.PackedLink
open Lean.Grind PackedHistory ReaderPolicy
open PackedRestriction (Tag Slot Dot Dimensions insertRow locate returning)
open BlockVariance BlockVariance.Reader WindowShear SpareCopies Panel
universe u
variable {K : Type u} [CommRing K] {s N B : Nat} {bs : List Batch} {l : List (Reader K N)}
noncomputable section
open Classical

def weight (B : Nat) (s₀ : Setup l) (P : Policy (Fin s) bs) (a : Fin 3)
    (u : Tag bs × Slot) (w : History bs) (d : Dot) (z : Space l) : K :=
  if classes s₀ P a w (coordLabels (roots l) z) = (locate B a P (w,d)).1 then
    insertRow B a w d u else 0

def vector (B : Nat) (s₀ : Setup l) (P : Policy (Fin s) bs) (a : Fin 3)
    (u : Tag bs × Slot) (n : Nat) (L : Dimensions)
    (v : History bs → Dot → Vec K (Space l)) (w : History bs) : Vec K (Space l) :=
  fun z => total (returning n L a) fun d => weight B s₀ P a u w d z * v w d z

variable (hb : 4 ≤ B) (s₀ : Setup l) (P : Policy (Fin s) bs) (a : Fin 3)
    (u : Tag bs × Slot) (w : History bs) (d : Dot) (z : Space l)

include hb
theorem retained (h : weight B s₀ P a u w d z ≠ 0) :
    (locate B a P (w,d)).2 = u.2 ∧
    (atSlot s₀ B P a u.2).Valid (coordLabels (roots l) z) w := by
  unfold weight at h
  split at h
  · rename_i eq
    have same : (locate B a P (w,d)).2 = u.2 := by
      apply Classical.byContradiction
      intro ne
      change ¬ PackedRestriction.place B w a d = u.2 at ne
      unfold insertRow MultiTensor.delta at h
      rw [ite_eq_right ne, Semiring.mul_zero] at h
      contradiction
    exact ⟨same, same ▸ (valid_placement hb s₀ P a w d _).mpr eq⟩
  · contradiction

theorem decision (h : weight B s₀ P a u w d z ≠ 0) :
    (atSlot s₀ B P a u.2).decision z = some ((execute P w).map (List.map Fin.val)) := by
  rw [← execute_nat]
  exact recover_exact _ _ _ _ w _ (retained hb s₀ P a u w d z h).2

theorem position (h : weight B s₀ P a u w d z ≠ 0) :
    PackedRestriction.recover B a (natural P)
      (classes s₀ P a w (coordLabels (roots l) z),u.2) = some (w,d) := by
  obtain ⟨eq,valid⟩ := retained hb s₀ P a u w d z h
  rw [← eq] at valid ⊢
  exact recovered hb _ _ _ _ _ _ valid

/-- At most one history and one dot pair use a given leg position,
even before the three legs interact. -/
theorem disjoint {w' : History bs} {d' : Dot} (h : weight B s₀ P a u w d z ≠ 0)
    (h' : weight B s₀ P a u w' d' z ≠ 0) : w = w' ∧ d = d' := by
  have e := Option.some.inj ((decision hb s₀ P a u w d z h).symm.trans
    (decision hb s₀ P a u w' d' z h'))
  rw [← execute_nat,← execute_nat] at e
  obtain rfl := execute_injective (natural P) e
  exact Prod.mk.inj (Option.some.inj ((position hb s₀ P a u w d z h).symm.trans
    (position hb s₀ P a u w d' z h')))

variable (n : Nat) (L : Dimensions) (v : History bs → Dot → Vec K (Space l))

theorem supports :
    (atSlot s₀ B P a u.2).Supports w (vector B s₀ P a u n L v w) := by
  intro i ne
  apply Classical.byContradiction
  intro bad
  apply ne
  refine (total_congr _ ?_).trans (total_zero _)
  intro j _
  have zero : weight B s₀ P a u w j i = 0 :=
    Classical.byContradiction fun e => bad (retained hb s₀ P a u w j i e).2
  rw [zero,Semiring.zero_mul]

theorem tensor (q : Word l) (valid : (atSlot s₀ B P a u.2).Valid q w) :
    let S := atSlot s₀ B P a u.2
    let y := vector B s₀ P a u n L v w
    S.control.product S.control.calendar y = Maps.tensor l (S.control.byRoot q) y :=
  (atSlot s₀ B P a u.2).history_tensor w q valid _ (supports hb s₀ P a u w n L v)

theorem sum :
    let S := atSlot s₀ B P a u.2
    let V := vector B s₀ P a u n L v
    S.control.product S.control.calendar (fun z => total (all bs) (fun w => V w z)) =
      fun z => total (all bs) (fun w => S.branch w (V w) z) :=
  (atSlot s₀ B P a u.2).on_sum (all bs) id _ (fun h _ => supports hb s₀ P a u h n L v)

end
end ThinMatmul.PackedLink
