import ThinMatmul.MultiInitialDigits
import ThinMatmul.BatchRestrictionSums

/-!
# Rank of a mixed initial state

A wire carries one common copy, three dot indices, and one evaluation
point per factor. Each map tests only the two dots incident with its
own leg. A diagonal sum leaves the factorwise polynomial identities.
-/

namespace ThinMatmul.MultiState.Config
open Lean.Grind ThinMatmul.MultiTensor ThinMatmul.BatchRestriction
open ThinMatmul.PackedDigit
open ThinMatmul.Panel (total total_congr)
universe u
variable {K : Type u} [Field K] {s : Nat} (G : Config s) {L : Fin s → Nat}

abbrev Point := Fin G.copies × Fin G.xy × Fin G.yz × Fin G.zx
abbrev Wire := G.Point × (Fin s → Nat)

def points : List G.Point :=
  cross (List.finRange G.copies) (cross (List.finRange G.xy)
    (cross (List.finRange G.yz) (List.finRange G.zx)))

theorem points_nd : G.points.Nodup :=
  cross_nodup (List.nodup_finRange _) (cross_nodup (List.nodup_finRange _)
    (cross_nodup (List.nodup_finRange _) (List.nodup_finRange _)))

theorem points_all (i : G.Point) : i ∈ G.points :=
  mem_pair (List.mem_finRange _) (mem_pair (List.mem_finRange _)
    (mem_pair (List.mem_finRange _) (List.mem_finRange _)))

def wires (L : Fin s → Nat) : List G.Wire := cross G.points (axes s L)

theorem wires_nd (L : Fin s → Nat) : (G.wires L).Nodup :=
  cross_nodup G.points_nd (axes_nodup _)

theorem wires_size (L : Fin s → Nat) :
    (G.wires L).length = G.copies * G.xy * G.yz * G.zx * (List.ofFn L).prod := by
  simp [wires,points,cross_length,axes_length,Nat.mul_assoc]

variable (q : ∀ i, Fin (L i) → K)

def left (x : G.X) (u : G.Wire) : K :=
  if x.1 = u.1.1 ∧ x.2.1 = u.1.2.1 ∧ x.2.2.1 = u.1.2.2.2 then
    G.linear q .x x.2.2.2 u.2 else 0

def right (y : G.Y) (u : G.Wire) : K :=
  if y.1 = u.1.1 ∧ y.2.1 = u.1.2.2.1 ∧ y.2.2.1 = u.1.2.1 then
    G.linear q .y y.2.2.2 u.2 else 0

def out (z : G.Z) (u : G.Wire) : K :=
  if z.1 = u.1.1 ∧ z.2.1 = u.1.2.2.2 ∧ z.2.2.1 = u.1.2.2.1 then
    G.linear q .z z.2.2.2 u.2 else 0

def weights : Maps (diag K (G.wires L)) (G.tensor K) :=
  ⟨G.left q,G.right q,G.out q⟩

def coord (x : G.X) (y : G.Y) (z : G.Z) : G.Point := (x.1,x.2.1,y.2.1,z.2.1)

theorem product (x : G.X) (y : G.Y) (z : G.Z) (u : G.Point) (j : Fin s → Nat) :
    G.left q x (u,j) * G.right q y (u,j) * G.out q z (u,j) =
      if G.coord x y z = u then
        if (x.1 = y.1 ∧ y.1 = z.1 ∧ y.2.1 = z.2.2.1) ∧
          (x.2.1 = y.2.2.1 ∧ z.2.1 = x.2.2.1) then
          G.linear q .x x.2.2.2 j * G.linear q .y y.2.2.2 j * G.linear q .z z.2.2.2 j
        else 0
      else 0 := by
  simp only [left,right,out,coord,Prod.ext_iff]
  grind

theorem weights_valid (large : ∀ i, (G.factors i).need ≤ L i)
    (distinct : ∀ i, Function.Injective (q i)) : (G.weights q).Valid := by
  intro x hx y hy z hz
  change G.X at x
  change G.Y at y
  change G.Z at z
  refine Eq.trans (diag_form _ (G.wires_nd L) (G.left q x) (G.right q y) (G.out q z)) ?_
  change total (G.wires L) (fun e => G.left q x e * G.right q y e * G.out q z e) =
    if G.good x y z then 1 else 0
  rw [wires,total_cross]
  simp only [G.product q,outside]
  rw [BatchRestriction.select _ G.points_nd _ (G.points_all _),
    G.linear_sum q large distinct _ _ _ (scheduled.mp hx) (scheduled.mp hy) (scheduled.mp hz)]
  unfold good
  split <;> simp_all

/-- This also permits longer evaluation schedules than strictly needed.
    A point set is chosen separately for every factor. -/
theorem initial (L : Fin s → Nat) (large : ∀ i, (G.factors i).need ≤ L i)
    (q : ∀ i, Fin (L i) → K) (distinct : ∀ i, Function.Injective (q i)) :
    ∃ R : Rank (G.tensor K),
      R.terms = G.copies * G.xy * G.yz * G.zx * (List.ofFn L).prod :=
  ⟨⟨G.Wire,inferInstance,G.wires L,G.wires_nd L,⟨G.weights q,G.weights_valid q large distinct⟩⟩,
    G.wires_size L⟩

end ThinMatmul.MultiState.Config
