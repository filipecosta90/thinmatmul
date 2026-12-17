import TossRootTiny

/-! The bounded-reward formulation, also at zero and one interval,
with mesh level written exactly as the binary ceiling. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 6000
namespace ThinMatmul.Border.Tail.Toss.Root
open Real
open Occupancy (duration occupy)
open Gains (A B)
noncomputable section
variable {δ σ x t c C L : ℝ} {n k : ℕ} {ts : List ℝ} {a b : Jobs} {w : List Bool}

theorem realize (ps : List Dyadic.Pair) (xs : Jobs) (nd : ps.Nodup)
    (h : xs.map Prod.fst = Dyadic.times ℝ ps) :
    ∃ z, ActualGains.choices z ps = xs := by
  induction ps generalizing xs with
  | nil =>
    obtain rfl := List.map_eq_nil_iff.mp h
    exact ⟨fun _ => false,rfl⟩
  | cons p ps ih =>
    cases xs with
    | nil => simp [Dyadic.times] at h
    | cons ti xs =>
      obtain ⟨t,i⟩ := ti
      obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
      simp only [List.map_cons,Dyadic.times,List.cons.injEq] at h
      obtain ⟨z,rfl⟩ := ih xs nd h.2
      refine ⟨fun q => if q = p then i else z q,?_⟩
      simp only [ActualGains.choices,List.map_cons,↓reduceIte,h.1]
      congr 1
      apply List.map_congr_left
      intro q hq
      have : q ≠ p := by rintro rfl; contradiction
      simp [this]

theorem exact_reward (hd : 0<δ) (hx : 2≤x) (nx : (n:ℝ)≤x)
    (lo : δ≤σ) (hi : σ≤1-δ) (hl : Real.logb 2 (2+x) ≤ L)
    (f : ℝ → ℝ) (hf : ∀ u, 0≤f u ∧ f u≤1) :
    ∃ z, let a := ActualGains.choices z (Dyadic.schedule ⌈Real.logb 2 (n:ℝ)⌉₊ n)
         occupy (times n) false f - 1/x^5 ≤ run (1/2) (moves a) (fun w =>
           f (occupation a w) * hit (Pass n σ (slope δ) (factor δ) L a) w) := by
  let F a := Pass n σ (slope δ) (factor δ) L a
  let good : Prize := fun a w => f (occupation a w) * hit (F a) w
  let bad : Prize := fun a => hit (fun w => ¬F a w)
  have fine := regular (hd.le.trans lo) (by linarith : σ≤1) n
  have le : joint σ (times n) (fun a w => f (occupation a w)) ≤
      joint σ (times n) (fun a w => good a w + bad a w) := by
    apply joint_mono fine.legal
    intro a _ w _
    by_cases u : F a w
    · simp [good,bad,hit,u]
    simpa [good,bad,hit,u] using (hf (occupation a w)).2
  rw [joint_occupation fine.legal,joint_add] at le
  have cut : joint σ (times n) bad ≤ 1/x^5 := failure hd hx nx lo hi hl
  obtain ⟨a,eq,chosen⟩ := pick fine.lo fine.hi (times n) (fun a =>
    run (1/2) (moves a) (good a))
  rw [times,List.reverse_reverse] at eq
  have nd := RunClock.no_repeat ((n-1).log2+1) 0 n
  rw [SharpGains.itinerary_eq,List.nodup_reverse] at nd
  obtain ⟨z,hz⟩ := realize (wide n) a nd eq
  refine ⟨z,?_⟩
  rw [←mesh_exact,hz]
  exact sub_le_iff_le_add.mpr (le.trans (add_le_add chosen cut))

end
end ThinMatmul.Border.Tail.Toss.Root
