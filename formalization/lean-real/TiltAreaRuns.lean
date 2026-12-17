import TiltArea

/-! The multiplicative copy reserve and all three width runs are paid
for once. The coefficient 2 is the exact number of roots divided by d. -/

set_option autoImplicit false

namespace ThinMatmul.RunLoans
open Real SingleRun
open Population (r ell)
open ShortListScale (Φ)
open BudgetTransfer (actualCopies)
open TiltGains (onTrace)
open ThinMatmul.Dyadic (Pair)
open RealScores (logarithm)
noncomputable section
variable {n d s K I M : ℕ} {a : Three n d M}

def TiltExact (T : Trace s n M) :=
  onTrace 1 T + onTrace 2 T = (s:ℝ)*((n:ℝ)*log 2) ∧
    SharpGains.total (M/(n:ℝ)) T.plan (Dyadic.schedule (Dyadic.level n) n) ≤
      (s:ℝ)/n*((M:ℝ)^2*log 2 + 9*M)

theorem trace_tilt (hn : 257 ≤ n) (z : Adaptive)
    (v : PackedHistory.History ((Adaptive.cfg n z).run s)) :
    TiltExact ((Adaptive.cfg n z).runTrace hn (z.hm n) s v) := by
  refine ⟨?_,SharpGains.run_loss _ hn (z.hm n) _ v⟩
  have e := TiltGains.exact_sides (z := z.pick) (s:=s) hn (z.hm n) v
  exact e.trans (by ring)

theorem exact_tilt_traces (hn : 513 ≤ n) (d : ℕ) (z : Adaptive) :
    let T := Adaptive.traces hn d z
    TiltExact T.a ∧ TiltExact T.b ∧ TiltExact T.c :=
  ⟨trace_tilt (by omega) z _,trace_tilt (by omega) z _,trace_tilt (by omega) z _⟩

private theorem tilt_run_append (n I : ℕ) (gs hs : Lists) :
    run n I (gs ++ hs) = run n (run n I gs) hs ∧
      (ready n I (gs ++ hs) → ready n I gs ∧ ready n (run n I gs) hs) := by
  induction gs generalizing I with
  | nil => exact ⟨rfl,fun h => ⟨trivial,h⟩⟩
  | cons g gs ih =>
    have u := ih (issued n I g)
    exact ⟨u.1,fun h => ⟨⟨h.1,(u.2 h.2).1⟩,(u.2 h.2).2⟩⟩

private theorem tilt_run_sole {T : Trace s n M} {X Y : ℕ} (hn : 257 ≤ n) (hm : M^2 ≤ n)
    (roots : 0 < s) (hs : s ≤ 2*n^5) (h : TiltExact T)
    (fit : ready n I T.lists) (x : funded (size 29 n s) X (receipts T 1))
    (y : funded (size 29 n s) Y (receipts T 2)) :
    area I X Y + (s:ℝ)*(n*log 2) ≤
      area (run n I T.lists) (close (size 29 n s) X (receipts T 1))
        (close (size 29 n s) Y (receipts T 2)) + 3330*(Φ n:ℝ) +
        (s:ℝ)/n*((M:ℝ)^2*log 2 + 9*M) := by
  have b := tilt_run_area T hn hm roots hs fit x y
  rw [add_assoc,h.1] at b
  rw [Φ,BlockVariance.sigma,← mul_assoc n,Nat.cast_mul,Nat.cast_mul]
  exact b.trans (add_le_add_right h.2 _)

theorem tilt_exact_area (hn : 257 ≤ n) (hm : M^2 ≤ n) (nd : n ≤ d) (hu : d ≤ n^5)
    (exact : TiltExact a.a ∧ TiltExact a.b ∧ TiltExact a.c)
    (fit : ready n I a.lists) (funds : ∀ i, (plans a i).financed 29 K n d) :
    area I (2^(K*d)) (2^(K*d)) + 2*(d:ℝ)*(n*log 2) ≤
      area (run n I a.lists) (final K a 1) (final K a 2) + 9990*(Φ n:ℝ) +
        2*(d:ℝ)/n*((M:ℝ)^2*log 2 + 9*M) := by
  obtain ⟨lo,mid,_,upper,sum⟩ := partition (by omega) nd
  have sum' : (first n d:ℝ) + second n d + last n d = 2*(d:ℝ) := by exact_mod_cast sum
  obtain ⟨eq₃,cut₃⟩ := tilt_run_append n I (a.a.lists ++ a.b.lists) a.c.lists
  obtain ⟨eq₂,cut₂⟩ := tilt_run_append n I a.a.lists a.b.lists
  obtain ⟨ab,c⟩ := cut₃ fit
  rw [eq₂] at c eq₃
  obtain ⟨u,v⟩ := cut₂ ab
  have f₁ := (funds 1)
  have f₂ := (funds 2)
  have h₁ := tilt_run_sole hn hm lo (by omega) exact.1 u f₁.1 f₂.1
  have h₂ := tilt_run_sole hn hm (lo.trans_le mid) (by omega) exact.2.1 v f₁.2.1 f₂.2.1
  have h₃ := tilt_run_sole hn hm (by omega) (by omega) exact.2.2 c f₁.2.2 f₂.2.2
  rw [Three.lists,eq₃]
  change area _ _ _ + _ ≤ area _ (close _ _ _) (close _ _ _) + _ + _
  simp only [Plan.two,Plan.one,plans] at h₁ h₂ h₃ ⊢
  have penalty := congrArg (fun w => w/n*((M:ℝ)^2*log 2 + 9*M)) sum'
  simp only [add_div] at penalty
  linarith only [h₁,h₂,h₃,penalty,congrArg (fun w => w*((n:ℝ)*log 2)) sum']

end
end ThinMatmul.RunLoans
