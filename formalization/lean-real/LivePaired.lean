import Adaptive
import LiveBack
namespace ThinMatmul.LiveCap.Inventory
open ThinMatmul.Dyadic (Pair)
open PackedBranch (Job Shapes Dots Layout Plan)
open PackedBranch.Parallel (Method Flow Split)
open LiveChart (First chooseDeck weave peel classes)
open MultiState (Shape scheduled)
open IntegralAlgebra (K)
open Adaptive (cfg)
open PackedHistory (Rank History Policy Batch)
noncomputable section
variable {n d m s k I : ℕ} {hm : 0 < m} {A V W : Dots} {F G : Shapes s}
  {full pre es rs ts : List Stamp} {e : Stamp} {z : Adaptive}
  {j : Job} {u : Method (K hm) j} {x : Board s n k (full ++ ts) A}

open LiveChart (useSecond second_iff)
namespace Inside
variable {y : Board s n k ((e::es) ++ ts) V}
    (b : Inside z x (e::es) y) (l : Layout s j) (h : Rank j.batch)
    (r : Match (cfg n z) e u)
theorem paired (i₂ : (x 2).P) (i₁ : (x 1).P) (c : Deck s full) (d : Deck s full) :
    ((b.advance l h r).Hit 2 i₂ (chooseDeck z s full d c) ∧
      (b.advance l h r).Hit 1 i₁ (chooseDeck z s full c d)) ↔
      (b.Hit 2 i₂ (chooseDeck z s full d c) ∧ b.Hit 1 i₁ (chooseDeck z s full c d)) ∧
      (0 ≠ j.batch.held → ∀ t, classes full d b.pre.length (l.position t).val =
          Split.bits l.active h t) := by
  rw [hit_advance,hit_advance,split_pick,split_pick]
  simp only [flag_head b.eq d,chooseDeck]
  by_cases ne : j.batch.held = 2
  · simp [ne,show useSecond z e = true from (second_iff r.stamp).mpr ne,and_assoc,and_comm]
  have alt := mt (second_iff r.stamp).mp ne
  by_cases he : j.batch.held = 1
  · simp [he,alt,and_assoc]
  have zero : j.batch.held = 0 := by omega
  simp [zero]

end Inside
end
end ThinMatmul.LiveCap.Inventory
