import LiveGrade

/-! A single grade on the entire retained product. The distribution
uses all possible split positions even when the policy skips some of
them. Passive coordinates have arbitrary common multiplicity. -/
namespace ThinMatmul.LiveChart
open WindowPower ChainRows.Prefix.Machine IntegralAlgebra
open GradedMoments BlockVariance
open Population (ell r)
open ThinMatmul.Dyadic (level)
attribute [local instance] Lean.Grind.Semiring.natCast

variable {X P : Type} {n D s : ℕ} {bs : List ℕ}

def grades (hn : 513 ≤ n) (hd : D ≤ n^5) (hs : s ≤ 4*D)
    (short : bs.length ≤ ell n^2) (h : ℕ) (ps : Schedule P) (nd : ps.entries.Nodup)
    {ms : List Move} (same : ms.Perm (blockMoves s (level n) bs))
    (e : (Tuple ms × P) ≃ X) :
    {r : Schedule (Carrier h s X) // r.entries.Nodup ∧
      Tests n D 7 r.entries (4*ell n) (grade e ∘ Prod.snd)} := by
  let passive := (Schedule.fin (h^s)).pair ps
  refine ⟨image ((tuples ms).pair passive) (pad h s e),?_,?_⟩
  · apply List.Nodup.map (pad h s e).injective
    exact Dense.distinct_pair _ _ (tuples_nd _) (Dense.distinct_pair _ _ (List.nodup_finRange _) nd)
  intro b hb hg
  refine .array _ (digits ℝ ms ++ [neutral ℝ passive.size]) ?_ ?_ ?_
  · simpa [BlockVariance.digits,same.length_eq] using count hn hd hs short
  · rw [unchanged,hb]
    change variance (BlockVariance.bits ℝ ms) ≤ _
    rw [variance_order same]
    apply (block_bound _ _ _ short).trans
    exact_mod_cast (show s*(2*ell n)^2 ≤ D*(4*ell n)^2 from
      (Nat.mul_le_mul_right _ hs).trans (by exact le_of_eq (by ring)))
  · rw [hg,outcomes_pad,← uniform ℝ ms]
    exact List.Perm.of_eq (by
      simp only [image,Schedule.pair,List.map_map,List.map_flatMap,List.flatMap_map]
      congr 1
      funext t
      simp [Function.comp_def,pad,grade,Schedule.size])

end ThinMatmul.LiveChart
