import ThinMatmul.BatchRestrictionTypes

/-!
# Sums over copies and residual dots

The source tensor enforces a common copy on all three legs, and
a common dot coordinate on both readers. These two identities
remove redundant summations before applying the split.
-/

namespace ThinMatmul.BatchRestriction
open Lean.Grind ThinMatmul.Panel ThinMatmul.Interpolate ThinMatmul.PackedDigit
universe u
variable {K : Type u} [Field K] {G R X Y Z : Type} [DecidableEq G] [DecidableEq R]

theorem total_cross (l : List X) (r : List Y) (f : X × Y → K) :
    total (cross l r) f = total l (fun i => total r (fun j => f (i,j))) := by
  rw [cross,sum_flatMap]
  simp only [total_map]

theorem outside (l : List X) (P : Prop) [Decidable P] (f : X → K) :
    total l (fun i => if P then f i else 0) = if P then total l f else 0 := by
  by_cases e : P <;> simp [e,total_zero]

theorem both (g : List G) (r : List R) (x : List X) (y : List Y) (z : List Z)
    (ng : g.Nodup) (nr : r.Nodup) (B : X → Y → Z → K)
    (L : G × X → K) (M : G × R × Y → K) (N : G × R × Z → K) :
    total (cross g x) (fun i =>
      total (cross g (cross r y)) (fun j => total (cross g (cross r z)) (fun k =>
        (if i.1 = j.1 ∧ i.1 = k.1 ∧ j.2.1 = k.2.1 then B i.2 j.2.2 k.2.2 else 0) *
        (L i * M j * N k)))) =
    total g (fun a => total r (fun b => total x (fun i => total y (fun j =>
      total z (fun k => B i j k * (L (a,i) * M (a,b,j) * N (a,b,k))))))) := by
  have eq (a u v : G) (b c : R) (w t : K) :
      (if a = u ∧ a = v ∧ b = c then w else 0)*t =
        if a = u then if a = v then if b = c then w*t else 0 else 0 else 0 := by
    by_cases h : a = u
    · subst u
      by_cases k : a = v <;> by_cases j : b = c <;> simp [k,j,Semiring.zero_mul]
    · simp [h,Semiring.zero_mul]
  rw [total_cross]
  apply total_congr
  intro a ha
  rw [← exchange x r (fun i b => total y (fun j => total z (fun k =>
    B i j k * (L (a,i) * M (a,b,j) * N (a,b,k)))))]
  apply total_congr
  intro i _
  simp only [total_cross,eq,outside]
  rw [select _ ng a ha]
  apply total_congr
  intro b hb
  apply total_congr
  intro j _
  rw [select _ ng a ha,select _ nr b hb]

end ThinMatmul.BatchRestriction
