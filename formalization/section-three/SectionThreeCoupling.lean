import SectionThreeSampling
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 5500
namespace ThinMatmul.Border.Refresh.Poisson
noncomputable section
open Real Finset MeasureTheory
open scoped Classical
variable {m n k : ℕ} {Z x y : Fin 3 → ℝ} {s t : List (Fin 3)} {i j o : Fin 3}
  {T d h u : ℝ} {ts : List ℝ} {f : (Fin 3 → ℝ) → ℝ}
/-! The comparison with left-endpoint occupation. If at most m points
remain, their entire sampling error is bounded by m times the step bound h.
There is no restriction on how many arrivals occur within one step. -/

def closeAt (h : ℝ) (m : ℕ) (x y : Fin 3 → ℝ) :=
  ∀ j, |x j - y j| + m*h ≤ 5

theorem same_step (a : closeAt h m x y) (o : Fin 3) (d : ℝ) :
    closeAt h m (bump o d x) (bump o d y) := by
  intro i
  simp only [bump,add_sub_add_right_eq_sub]
  exact a i

theorem used_step (a : closeAt h (m+1) x y) (o : Fin 3)
    (hd : 0 ≤ d) (dh : d ≤ h) {z : Fin 3 → ℝ} (e : room x d z) {k : ℕ} (le : k ≤ m) :
    closeAt h k z (bump o d y) := by
  intro i
  have p := a i
  rw [Nat.cast_succ,←le_sub_iff_add_le,abs_le] at p
  rw [← le_sub_iff_add_le,abs_le]
  have v := e i
  have w := room_end o y hd i
  have u := mul_le_mul_of_nonneg_right (show (k:ℝ) ≤ m by exact_mod_cast le) (hd.trans dh)
  constructor <;> linarith

theorem sampled (hz : Valid Z) (ht : Ready ts) (hp : 0 ≤ h)
    (hs : ∀ u ∈ ts, -log (1-u) ≤ h) (c : Fin 3 → ℝ)
    (o : Fin 3) (near : closeAt h m x y) :
    upto Z (test c) o x (spanTime ts) m ≤ sample Z c y ts o := by
  induction ts generalizing o m x y with
  | nil =>
    rw [show spanTime [] = 0 from rfl,upto_nil]
    exact sample_nil o c fun j =>
      (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg m) hp)).trans (near j)
  | cons u ts ih =>
    let d := -log (1-u)
    have hd : 0 ≤ d := neg_nonneg.mpr (log_nonpos (by linarith [ht.head]) (by linarith [ht.head]))
    have dh : d ≤ h := hs _ List.mem_cons_self
    have rest : ∀ v ∈ ts, -log (1-v) ≤ h := fun v a => hs _ (List.mem_cons_of_mem _ a)
    have main := ih ht.tail rest o (same_step near o d)
    let C := sample Z c (bump o d y) ts
    have cp : ∀ j, 0 ≤ C j := sample_pos hz ht.tail _ _
    rw [sample_cons hz ht.head.2,show spanTime (u::ts) = d+spanTime ts from rfl]
    cases m with
    | zero =>
      rw [upto_zero,bump_add] at main
      rw [upto_zero]
      exact main.trans (le_add_of_nonneg_right (no_more hz cp hd))
    | succ m =>
      rw [renewal (test_cont c)]
      refine add_le_add main (after_hit (test_cont c) hz hd o ?_)
      intro t ht' j
      rw [show d+spanTime ts-t = d-t+spanTime ts by ring]
      refine first_hit hz (test_cont c) (sub_nonneg.mpr ht'.2) cp j ?_
      intro z e i k le
      exact ih ht.tail rest i (used_step near o hd dh (room_drop o ht'.1 ht'.2 e) le)

theorem observed (hz : Valid Z) (ht : Ready ts) (hp : 0 ≤ h)
    (hs : ∀ u ∈ ts, -log (1-u) ≤ h) (small : (m:ℝ)*h ≤ 5)
    (time : spanTime ts=n*log 2) (o : Fin 3) :
    exp (-spanTime ts) * upto Z (test (fun i => spanTime ts*Z i)) o 0 (spanTime ts) m ≤
      expect Z ts (onTime Z n ts o) := by
  let c := fun i => spanTime ts * Z i
  have near : closeAt h m 0 0 := by intro j;simpa using small
  have e := mul_le_mul_of_nonneg_left (sampled hz ht hp hs c o near) (exp_pos (-spanTime ts)).le
  unfold sample at e
  rw [←mul_assoc,←exp_add,neg_add_cancel,exp_zero,one_mul] at e
  have eq : checkTime c 0 ts o = onTime Z n ts o := by
    funext w
    simp [checkTime,onTime,c,time]
  rw [eq] at e
  exact e

end
end ThinMatmul.Border.Refresh.Poisson
