import ThinMatmul.PackedFourierInitial
import ThinMatmul.IntegralLayersTotal
import ThinMatmul.GroupedRectCombine

/-! Crop the four dimensions to an arbitrary simultaneous rectangular
product, and read the three rows on each equation of the diagonal. -/
namespace ThinMatmul.PackedFourier
open Lean.Grind MultiTensor
open MultiState (Config Shape)
open PackedBranch (Dots Shapes config)
open GroupedRect.Combine (Block blocks)
open OuterBlocks (simultaneous)
open GroupedCopies (Target)
open IntegralLayers (contraction)
universe u
variable {K : Type u} [CommRing K] {s n A I x y k C : Nat}
  {F G : Shapes s} {V : Dots} {ts : List Ticket}

def live (G : Shapes s) := ∀ i, 0 < (G i).x ∧ 0 < (G i).y ∧ 0 < (G i).z

section
variable (G : Config s) (copies : I ≤ G.copies) (rows : x ≤ G.zx)
  (cols : y ≤ G.xy) (inner : k ≤ G.yz)
def terminal (h : live G.factors) :
    Restriction (G.tensor K) (simultaneous K I x y k) := by
  let a : GroupedRect.Combine.Block I x y → G.X := fun i =>
    (Fin.castLE copies i.1,Fin.castLE cols i.2.2,Fin.castLE rows i.2.1,fun _ => 0)
  let b : GroupedRect.Combine.Block I y k → G.Y := fun j =>
    (Fin.castLE copies j.1,Fin.castLE inner j.2.2,Fin.castLE cols j.2.1,fun _ => 0)
  let c : GroupedRect.Combine.Block I x k → G.Z := fun o =>
    (Fin.castLE copies o.1,Fin.castLE rows o.2.1,Fin.castLE inner o.2.2,fun _ => 0)
  letI : DecidableEq (G.tensor K).X := inferInstanceAs (DecidableEq G.X)
  letI : DecidableEq (G.tensor K).Y := inferInstanceAs (DecidableEq G.Y)
  letI : DecidableEq (G.tensor K).Z := inferInstanceAs (DecidableEq G.Z)
  refine ⟨_,route_valid (B := simultaneous K I x y k) G.distinct a b c ?_ ?_ ?_ ?_⟩
  · exact fun _ _ => MultiState.scheduled.mpr (fun i => (h i).1)
  · exact fun _ _ => MultiState.scheduled.mpr (fun i => (h i).2.1)
  · exact fun _ _ => MultiState.scheduled.mpr (fun i => (h i).2.2)
  · intro i _ j _ o _
    simp only [Config.tensor,Config.good,a,b,c,MultiTerminal.eq_zero,simultaneous,
      Tensor.prod,diag,delta,OuterBlocks.matrix,PackedBranch.cast_eq]
    grind
end

/-- Correctness of the contraction whenever the three programs supply
the separate rows at the chosen ports. -/
theorem contract {S T U : Type} (f : Copies.Hom Int K)
    (R : Rank (simultaneous K I x y k))
    (ports : Fin R.terms → S × T × U)
    (i : GroupedRect.Combine.Block I x y) (j : GroupedRect.Combine.Block I y k) (o : GroupedRect.Combine.Block I x k)
    (a : S → K) (b : T → K) (c : U → K)
    (fa : ∀ w, a (ports w).1 = R.formula.maps.left i (R.wires.get w))
    (fb : ∀ w, b (ports w).2.1 = R.formula.maps.right j (R.wires.get w))
    (fc : ∀ w, c (ports w).2.2 = R.formula.maps.out o (R.wires.get w)) :
    contraction ((List.finRange R.terms).map ports) a b c = f.map ((Target I x y k).coeff i j o) := by
  letI := R.eq
  have e := R.formula.valid i ((blocks I x y).covers i) j ((blocks I y k).covers j)
    o ((blocks I x k).covers o)
  rw [diag_form _ R.distinct,← MultiTerminal.get_sum] at e
  rw [GroupedCopies.entry,← e]
  unfold contraction GradedExpansion.Plan.sumOn ScanCircuit.sumOn
  rw [List.map_map]
  exact congrArg List.sum (congrArg (List.map · (List.finRange R.terms)) (funext fun w => by
    simp only [Function.comp_apply,fa,fb,fc]))

noncomputable def Chain.formula (p : Chain s n ts F G) (hn : 0 < n)
    (small : ∀ l ∈ trace ts, SingleRun.admissible n l)
    (supply : ∀ l ∈ trace ts, Orders K n l) (A : Nat) (V : Dots)
    (q : Fin s → Transform K C) (large : ∀ i, (F i).need ≤ (q i).n)
    (copies : I ≤ SingleRun.run n A (trace ts)) (rows : x ≤ roll n V ts 1)
    (cols : y ≤ roll n V ts 2) (inner : k ≤ roll n V ts 0) (h : live G)
    (reader : PackedBranch.Group.Reader K := PackedBranch.Group.direct K) :
    Rank (simultaneous K I x y k) :=
  ((initial (config A V F) q large).restrict (p.play hn small supply A V reader)).restrict
    (terminal (config (SingleRun.run n A (trace ts)) (roll n V ts) G) copies rows cols inner h)

end ThinMatmul.PackedFourier
