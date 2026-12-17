import ThinMatmul.PackedBranchReturned

/-!
# The packed group as a restriction between two configurations

Given the batch layouts, the actual pooled counts, and evaluation
points, build every matrix of the restriction. The output shape
displays the complete copy count and the dimensions on each pair.
-/
namespace ThinMatmul.PackedBranch
open Lean.Grind ThinMatmul.MultiTensor ThinMatmul.MultiState
open ThinMatmul.PackedHistory (Batch all)
open ThinMatmul.PackedRestriction (Dimensions Wide Points plus sizes auxiliary auxRank aux_terms budget)
universe u
variable {K : Type u} [Field K] {s H d B : Nat} {bs : List (List Job)} {V : Dots}
  {F G : Shapes s} {L P : Dimensions}

namespace Group
noncomputable section

def byRank {K : Type u} [CommRing K] (g : Group s H bs V F G) (A : Nat) (pos : 0 < H)
    (hb : 4 ≤ B) (enough : Wide B (batches bs) d)
    (small : ∀ b ∈ batches bs, b.s ≤ B) (r : Rank (auxiliary K B d (batches bs) L))
    (reader : Reader K := direct K) :
    Restriction ((config A V F).tensor K)
      ((config (A/r.terms*(all (batches bs)).length)
        (times (finalDots H bs V) (volume d L)) G).tensor K) := by
  letI := r.eq
  let I := A/r.terms
  let start := reserveCopies K A V F r.wires
  let middle := (g.read K reader I pos).byRank g.policy hb enough small L
    (Config.distinct (config I V F)) r
  let done := combine K (batches bs) I (finalDots H bs V) G d L
  exact (start.thenDo middle).thenDo done

/-- The auxiliary tensor and all history indices have been absorbed
into the ordinary copy and dot coordinates. No branch maps, summation
hypotheses or separation properties are input to this construction. -/
def restriction (g : Group s H bs V F G) (A : Nat) (pos : 0 < H)
    (hb : 4 ≤ B) (enough : Wide B (batches bs) d)
    (small : ∀ b ∈ batches bs, b.s ≤ B) (L P : Dimensions) (q : Points K P)
    (distinct : ∀ a i, i < d → Function.Injective (q a i))
    (room : ∀ a i, i < d → plus (sizes B (batches bs)) L a i ≤ P a i) :
    Restriction ((config A V F).tensor K)
      ((config (((batches bs).map Batch.M).prod * (A / budget B d (batches bs) P))
        (times (finalDots H bs V) (volume d L)) G).tensor K) := by
  have f := g.byRank A pos hb enough small (auxRank B d (batches bs) L P q distinct room)
  rw [aux_terms,PackedHistory.all_length,Nat.mul_comm (A / _)] at f
  exact f

end
end Group
end ThinMatmul.PackedBranch
