import ThinMatmul.GroupedRect

/-! Share every vector of first forms across all blocks in its group.
Charge a panel even for the last, partially filled block of a group. -/
namespace ThinMatmul.GroupedRect.Recipe
open Lean.Grind ScanCircuit FiniteFormula
universe w
variable {K : Type w} [CommRing K] {a b k u v m : Nat} {A Q : Type}
  (F : Recipe K a b k A Q) [DecidableEq A] (C : F.Networks u v)
  {P : Panel.Plan u v m} (D : Panel.Fast K P)

def work :=
  C.first.cost + v*C.right.cost + (F.panels m).length * D.work + u*C.decode.cost

def products (P : Panel.Plan u v m) := (F.panels m).length * P.products

theorem grouping [DecidableEq Q] (ok : F.Correct) (pos : 0 < min u v) :
    ∃ (m : Nat) (hv : 0 < m) (P : Panel.Plan u v m) (D : Panel.Fast K P),
      D.Valid ∧ m^262144 ≤ min u v ∧ min u v < (m+1)^262144 ∧ m*m ≤ min u v ∧
      (F.panels m).length*m ≤ F.pool.size*m + F.wires.size ∧
      P.products*m ≤ u*v*(m+15) ∧ D.work ≤ 100000000000*u*v ∧
      F.products P = (F.panels m).length * P.products ∧
      F.work C D = C.first.cost + v*C.right.cost + (F.panels m).length * D.work +
        u*C.decode.cost ∧
      ∀ X Y o, F.execute C D hv X Y (Nat.lt_of_lt_of_le pos (Nat.min_le_left ..)) o =
        sumOn (List.finRange (b*v)) (fun j => X (o.1,j)*Y (j,o.2)) := by
  obtain ⟨m,hv,_,width,large⟩ := Narrow.maximal (t := 262144) (m := 1) (by decide)
    pos (by simpa only [Nat.one_pow] using (show 1 ≤ min u v from pos))
  obtain ⟨P,price,scan⟩ := Panel.thin_work (v := m) (a := u) (b := v)
    (Nat.le_trans width (Nat.min_le_left ..)) (Nat.le_trans width (Nat.min_le_right ..)) hv
  obtain ⟨D,valid,cost,_⟩ := scan (K := K)
  refine ⟨m,hv,P,D,valid,width,large,?_,F.panel_count m,price,cost,rfl,rfl,?_⟩
  · rw [← Nat.pow_two]
    exact Nat.le_trans (Nat.pow_le_pow_right hv (by decide : 2 ≤ 262144)) width
  · exact fun X Y => F.execute_correct C D hv X Y valid ok _

end ThinMatmul.GroupedRect.Recipe
