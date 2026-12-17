import LiveChart

/-! A single grade on the entire retained product. The distribution
uses all possible split positions even when the policy skips some of
them. Passive coordinates have arbitrary common multiplicity. -/
namespace ThinMatmul.LiveChart
open WindowPower ChainRows.Prefix.Machine IntegralAlgebra
open GradedMoments BlockVariance
open Population (ell r)
open ThinMatmul.Dyadic (level)
attribute [local instance] Lean.Grind.Semiring.natCast
noncomputable section
variable {X P : Type} {n D s : ℕ} {bs : List ℕ}

theorem count (hn : 513 ≤ n) (hd : D ≤ n^5) (hs : s ≤ 4*D)
    (short : bs.length ≤ ell n^2) :
    (blockMoves s (level n) bs).length+1 ≤ n^7 := by
  have small := (Population.mesh_size (n:=n) (by omega)).2.2
  have budget : r n * bs.length ≤ 32*n := by
    have h := Nat.mul_le_mul_left (r n) (short.trans (Population.ell_square n))
    rw [show r n * (8*r n) = 8*(r n*r n) by ring] at h
    omega
  have lt : 512*n < n^2 := by rw [pow_two]; exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  apply Nat.succ_le_of_lt
  calc
    _ ≤ 4*s*r n*bs.length := block_size .. 
    _ = 4*s*(r n*bs.length) := by ring
    _ ≤ 4*(4*n^5)*(32*n) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (hs.trans (Nat.mul_le_mul_left _ hd))) budget
    _ = n^5*(512*n) := by ring
    _ < n^5*n^2 := Nat.mul_lt_mul_of_pos_left lt (Nat.pow_pos (by omega))
    _ = n^7 := by ring

def image (a : Schedule X) (f : X ≃ P) : Schedule P where
  entries := a.entries.map f
  covers y := List.mem_map.mpr ⟨f.symm y,a.covers _,f.apply_symm_apply y⟩

def grade {ms : List Move} (e : (Tuple ms × P) ≃ X) (x : X) : ℝ :=
  center ℝ ms (e.symm x).1

def pad {ms : List Move} (h s : ℕ) (e : (Tuple ms × P) ≃ X) :
    (Tuple ms × Fin (h^s) × P) ≃ Carrier h s X where
  toFun t := ((Space.address h s).symm t.2.1,e (t.1,t.2.2))
  invFun i := ((e.symm i.2).1,Space.address h s i.1,(e.symm i.2).2)
  left_inv i := by simp
  right_inv i := by simp

theorem law (hn : 513 ≤ n) (hd : D ≤ n^5) (hs : s ≤ 4*D)
    (short : bs.length ≤ ell n^2) (h : ℕ) (ps : Schedule P) (nd : ps.entries.Nodup)
    {ms : List Move} (same : ms.Perm (blockMoves s (level n) bs))
    (e : (Tuple ms × P) ≃ X) :
    ∃ r : Schedule (Carrier h s X), r.entries.Nodup ∧
      Tests n D 7 r.entries (4*ell n) (grade e ∘ Prod.snd) := by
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

end
end ThinMatmul.LiveChart
