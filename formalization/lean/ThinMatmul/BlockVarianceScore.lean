import ThinMatmul.BlockVarianceScoreRoots

/-!
# Corrected reader steps and simultaneous grade tests

The local routing lemma supplies the unit increase of the actual
integer score. Centering does not change the increment. A block
can arrange digits by root instead of by visit without affecting
the variance, since it only permutes the same list of biases.
-/
namespace ThinMatmul
open Lean.Grind Std GradedMoments
attribute [local instance] Semiring.natCast
universe u v
variable {A : Type v} [Field A] [LE A] [LT A] [LawfulOrderLT A] [IsLinearOrder A]
  [OrderedRing A] {K : Type u} [CommRing K] {N m n d τ k b : Nat}

namespace Window.Split
variable {D : ReaderResidue.Digits N m} {p : D.Labels → ReaderResidue.Shape N}
  [DecidableEq (Sigma (Point p))]

theorem centered_grades (hN : 2 ≤ N) (l : List (Split K p))
    (f : Layer.Step K (Sigma (Point p)) (N^5*N^192)) (hf : f ∈ corrections hN l)
    (s : Sigma (Point p)) :
    D.centeredScore A (f s).main.1.1 = D.centeredScore A s.1 ∧
    ∀ a ∈ (f s).extra, D.centeredScore A a.1.1 = D.centeredScore A s.1 + 1 := by
  obtain ⟨eq,_,moves⟩ := grades hN l f hf s
  constructor
  · rw [eq]
  · intro a ha
    rw [ReaderResidue.Digits.centeredScore,ReaderResidue.Digits.centeredScore,
      moves a ha,Semiring.natCast_succ]
    grind
end Window.Split

namespace BlockVariance

theorem variance_order {l r : List Move} (order : l.Perm r) :
    variance (bits A l) = variance (bits A r) :=
  perm_sum _ _ (((order.map fun x => x.digit A).map Digit.bit).map Bit.var)

namespace Reader
open ThinMatmul.WindowShear (Labels allLabels slots observe multiplicity)

theorem block_variance (l : List (Reader K N)) (bands : List Nat) (short : bands.length ≤ k^2)
    (same : (moves l).Perm (blockMoves d b bands)) :
    variance (bits A (moves l)) ≤ (d:A)*((2*k:Nat):A)^2 := by
  rw [variance_order same]
  exact block_bound d b bands short

theorem slots_distributed (l : List (Reader K N)) (hn : 0 < n) (ht : 0 < τ)
    (small : variance (bits A (moves l)) ≤ (d:A)*(τ:A)^2)
    (h : Nat) {B : Nat} (flat : ∀ x, multiplicity (roots l) x = B) :
    Distributed (fun z => scale A n τ * centered A l (observe h (roots l) z))
      (gap A n d) (slots h (roots l)).entries := by
  have eq := labels_law A h _ flat (decode l) (List.Perm.of_eq (order l))
  apply from_grades (digits:=digits A (moves l) ++ [neutral A (h^(roots l).length*B)])
      hn ht (normalize hn ht) (normalize_gap hn d)
  · rw [unchanged]; exact small
  · have y := eq.map (fun x => scale A n τ*x)
    simpa only [List.map_map,Function.comp_def,centered_eq] using y

/-- The two tests apply to the same enumerated cells of a varying
shear, including passive reserve coordinates. -/
theorem simultaneous (l : List (Reader K N)) (hn : 0 < n) (hk : 0 < k)
    (bands : List Nat) (short : bands.length ≤ k^2)
    (same : (moves l).Perm (blockMoves d b bands))
    (h σ : Nat) {B : Nat} (flat : ∀ x, multiplicity (roots l) x = B)
    (few : l.length ≤ 2*d) (bias : Layer.Bias A)
    (D : Labels (roots l) → WindowShear.Matrices (roots l)) (p : Nat) (dir : Bool) :
    let sh := WindowShear.varyShear bias h (roots l) D p dir
    let live := rows sh.rows (reserves h (d*σ-l.length)).entries
    Distributed (fun x => scale A n (2*k) * centered A l (observe (h+1) (roots l) x.1))
      (gap A n d) live ∧
    Distributed (fun x => scale A n 2 * sh.grade x.1) (gap A n d) live := by
  have var := block_variance (A:=A) l bands short same
  have eq : (WindowShear.varyShear bias h (roots l) D p dir).rows =
      (slots (h+1) (roots l)).entries :=
    WindowShear.shear_rows h (roots l) bias p 1 dir
  dsimp only
  constructor
  · rw [eq]
    exact repeat_passive (slots_distributed l hn (by omega : 0 < 2*k) var (h+1) flat) _
  · apply passive hn (by decide : 0 < 2) _ _ _ (WindowShear.varyShear bias h (roots l) D p dir).law
    apply Std.le_trans (variance_range _).2
    rw [List.length_map,← Semiring.natCast_pow,← Semiring.natCast_mul]
    apply OrderedRing.natCast_le_natCast_of_le
    apply Nat.le_trans (Nat.le_of_eq (WindowShear.shear_bits bias h (roots l) p (1:K) dir))
    rw [roots,List.length_map]
    omega

end Reader
end BlockVariance
end ThinMatmul
