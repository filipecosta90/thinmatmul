import RationalStopInteger

/-! Generate the two integer tests for each interval, retaining their
order and their full masks. At run time the grade functions are replaced
by the fixed integer alphabet. -/
set_option autoImplicit false
namespace ThinMatmul.RationalStop.Integer
open WindowPower WeightedScan WeightedRows
variable {S : Type}

structure Panel (S : Type) where
  lo : ℕ
  hi : ℕ
  scores : Bool → Axis S

def panel (s : Schedule S) (γ : ℚ) (n : ℕ) (b : Band S ℚ) : Panel S :=
  ⟨b.lo,b.hi,fun v => axis s (Cutoff.score (b.z n) γ v) γ⟩

def selects (a : Axis S) (w : List S) := (probe a w 0).high

def accepted (a : Axis S) (s : Schedule S) (t : ℕ) :=
  (words s.entries t).filter (selects a)

theorem selects_eq (s : Schedule S) (r : S → ℚ) (γ : ℚ) (w : List S) :
    selects (axis s r γ) w = decide ((w.length:ℚ)*γ ≤ value r w) :=
  (at_word s r γ w 0).2 rfl

theorem accepted_eq (s : Schedule S) (r : S → ℚ) (γ : ℚ) (t : ℕ) :
    accepted (axis s r γ) s t = requested r s.entries γ t := by
  apply List.filter_congr
  intro w hw
  rw [selects_eq,((mem_words _ _ _).mp hw).1]

def Panel.mark (p : Panel S) (j : ℕ) (w : List S) :=
  decide (p.lo ≤ j ∧ j ≤ p.hi) &&
    (selects (p.scores true) w || selects (p.scores false) w)

theorem mark_eq (s : Schedule S) (γ : ℚ) (n : ℕ) (b : Band S ℚ)
    (j t : ℕ) (z : Tuple S t) :
    (panel s γ n b).mark j (entries t z) = b.marked n γ j t z := by
  have len := ((mem_words _ _ _).mp (covered s t z)).1
  apply Bool.eq_iff_iff.mpr
  rw [← b.marked_iff s t γ n j z,b.saved_iff,Cutoff.stored_iff,
    Cutoff.high_iff _ _ _ len]
  simp only [Panel.mark,panel,selects_eq,len,Bool.and_eq_true,Bool.or_eq_true,
    decide_eq_true_eq,covered,true_and]
  rw [←and_assoc]
  exact and_congr ⟨of_decide_eq_true,decide_eq_true⟩ Iff.rfl

def stopAt (ps : List (Panel S)) (j : ℕ) (w : List S) := ps.any fun p => p.mark j w

theorem stop_eq (s : Schedule S) (γ : ℚ) (n : ℕ) (bs : List (Band S ℚ))
    (j t : ℕ) (z : Tuple S t) :
    stopAt (bs.map (panel s γ n)) j (entries t z) = stop bs t γ n j z := by
  simp only [stopAt,stop,List.any_map,Function.comp_def,mark_eq]

def cache (s : Schedule S) (t : ℕ) (ps : List (Panel S)) :=
  ps.flatMap fun p => (List.range' p.lo (p.hi + 1 - p.lo)).flatMap fun j =>
    (accepted (p.scores true) s t ++ accepted (p.scores false) s t).map (Prod.mk j)

theorem cache_eq (s : Schedule S) (γ : ℚ) (n : ℕ) (bs : List (Band S ℚ)) (t : ℕ) :
    cache s t (bs.map (panel s γ n)) = cacheList bs s t γ n := by
  simp only [cache,cacheList,List.flatMap_map,panel,Band.saved,Band.times,Band.duration,
    Cutoff.stored,accepted_eq]

end ThinMatmul.RationalStop.Integer
