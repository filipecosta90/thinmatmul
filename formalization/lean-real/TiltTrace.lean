import TiltGains

/-! The actual scores are independent of history. The sum of the two
side scores equals the entire mesh duration times the root count. -/

set_option autoImplicit false

namespace ThinMatmul.TiltGains
open RunClock PackedHistory RealScores
open ZeroTilt (heldCount retained)
open ThinMatmul.Dyadic (Pair)
open SingleRun (Trace)
open ActualGains (score time total coord pairs)
noncomputable section

variable {n M s : ℕ} {z : Pair → Bool} {c : Counts} {ρ : ℝ}

private theorem pair_identity (j : Fin 3) (p : Pair) (c : Counts) :
    let f := (cfg n M z).rule p false
    let g := (cfg n M z).rule p true
    let a := c.side (z p)
    let b := (f.step a).turn
    held j p [f.Y a,f.Z a] [g.Y b,g.Z b] = earn n M z p c (axis j) := by
  have hy : min ((cfg n M z).raw p false c.y) c.y ≤ c.y := min_le_right _ _
  have hz : min ((cfg n M z).raw p false c.z) c.z ≤ c.z := min_le_right _ _
  have h : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases h with rfl|rfl|rfl <;> cases eq : z p <;>
    simp [held,heldCount,retained,Rule.Y,Rule.Z,Rule.step,Counts.side,Counts.turn,
      Config.rule,axis,earn,mix,mid,coord,total,eq,Nat.cast_sub hy,Nat.cast_sub hz] <;> ring

private theorem run_identity (j : Fin 3) (ps : List Pair) (nd : ps.Nodup)
    (w : State s c) (v : History ((cfg n M z).batches ps c)) (g : Option Bool → ℝ) :
    (ps.foldl (fun a p => visit n M z p a) ⟨c,g⟩).gain (axis j) =
      g (axis j) + (ps.map fun p => held j p
        ((cfg n M z).logs ps w v p false).batches
        ((cfg n M z).logs ps w v p true).batches).sum := by
  induction ps generalizing c g with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨i,k,r,t,v⟩ := v
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
    let d := cfg n M z
    let f := d.rule p false
    let u := d.rule p true
    let w₀ := w.side (z p)
    let w₁ := (w₀.move f i k).turn
    let w₂ := (w₁.move u r t).turn.side (z p)
    let v₀ : History (d.batches (p::ps) c) := (i,k,r,t,v)
    have e : (ps.map fun q => held j q (d.logs (p::ps) w v₀ q false).batches
        (d.logs (p::ps) w v₀ q true).batches) =
        (ps.map fun q => held j q (d.logs ps w₂ v q false).batches
          (d.logs ps w₂ v q true).batches) := by
      apply List.map_congr_left
      intro q h
      have nq : q ≠ p := by rintro rfl; contradiction
      simp only [v₀,Config.logs,nq,↓reduceIte]
      rfl
    have h : held j p (d.logs (p::ps) w v₀ p false).batches
        (d.logs (p::ps) w v₀ p true).batches = earn n M z p c (axis j) := by
      simp only [v₀,Config.logs,Bool.false_eq_true,↓reduceIte]
      exact pair_identity j p c
    rw [List.foldl_cons,List.map_cons,List.sum_cons,h,e]
    refine (ih nd w₂ v (fun j => g j + earn n M z p c j)).trans ?_
    exact add_assoc _ _ _

theorem trace_identity (hn : 257 ≤ n) (hm : M^2 ≤ n) (j : Fin 3) (v : History ((cfg n M z).run s)) :
    onTrace j ((cfg n M z).runTrace hn hm s v) =
      (actual n M s z (pairs n)).gain (axis j) := by
  have he : (cfg n M z).route = (pairs n).reverse := SharpGains.itinerary_eq _ _
  have nodup : (cfg n M z).route.Nodup := RunClock.no_repeat _ _ _
  have h := run_identity (z := z) j _ nodup (start s) v (fun _ => 0)
  rw [zero_add] at h
  rw [← List.sum_reverse,← List.map_reverse] at h
  conv_lhs at h => rw [he,List.foldl_reverse]
  conv_rhs at h => arg 1; arg 2; rw [he,List.reverse_reverse]
  exact h.symm


private theorem sum_sides (n M s : ℕ) (z : Pair → Bool) (ps : List Pair) :
    let a := actual n M s z ps
    total a.count = s ∧ a.gain (axis 1) + a.gain (axis 2) =
      (s:ℝ)*Gains.duration logarithm (Dyadic.times ℝ ps) := by
  induction ps with
  | nil =>
    refine ⟨rfl,?_⟩
    simp [actual,Gains.duration,Dyadic.times]
  | cons p ps ih =>
    let a := actual n M s z ps
    obtain ⟨ht,hs⟩ := ih
    change total a.count = s at ht
    refine ⟨(advance_total _ a.count).trans ht,?_⟩
    change a.gain (axis 1) + a.gain (axis 2) =
      (s:ℝ)*Gains.duration logarithm (Dyadic.times ℝ ps) at hs
    change (a.gain (axis 1) + earn n M z p a.count (axis 1)) +
      (a.gain (axis 2) + earn n M z p a.count (axis 2)) = _
    have h : Gains.duration logarithm (Dyadic.times ℝ (p :: ps)) =
        score p + Gains.duration logarithm (Dyadic.times ℝ ps) := by
      simp [Gains.duration,Dyadic.times,score,time]
    rw [h]
    change (a.gain (axis 1) + earn n M z p a.count (some true)) +
      (a.gain (axis 2) + earn n M z p a.count (some false)) = _
    cases e : z p <;> simp [earn,e,ht] <;> linarith

theorem exact_sides (hn : 257 ≤ n) (hm : M^2 ≤ n) (v : History ((cfg n M z).run s)) :
    let a := (cfg n M z).runTrace hn hm s v
    onTrace 1 a + onTrace 2 a = (n:ℝ)*s*Real.log 2 := by
  dsimp only
  rw [trace_identity hn hm,trace_identity hn hm]
  have h := (sum_sides n M s z (pairs n)).2
  have eq : Gains.duration logarithm (Dyadic.times ℝ (pairs n)) = n*Real.log 2 :=
    (Dyadic.totals logarithm (show 2 ≤ n by omega)).2.2.2.1
  rw [h,eq]
  ring

theorem of_near (hn : 257 ≤ n) (hm : M^2 ≤ n) (good : near ρ n M s z)
    (v : History ((cfg n M z).run s)) :
    Balanced ρ ((cfg n M z).runTrace hn hm s v) := by
  intro j
  have e : rate ρ n M j * (n:ℝ) * s * Real.log 2 = target ρ n M s (axis j) := by
    by_cases h : j = 0
    · simp [rate,target,axis,h,fraction,tilt]; ring
    · by_cases h' : j = 1 <;> simp [rate,target,axis,h,h',law] <;> ring
  rw [trace_identity hn hm,e]
  exact good _

/-- A single choice of second legs attains the three scores for all run
sizes and every rank history. -/
theorem scored (hn : 257 ≤ n) (hm : M^2 ≤ n) (hρ : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    ∃ z, ∀ s (v : History ((cfg n M z).run s)),
      Balanced ρ ((cfg n M z).runTrace hn hm s v) := by
  obtain ⟨z,h⟩ := balanced hn hm hρ h1
  exact ⟨z,fun s v => of_near hn hm (h s) v⟩

end
end ThinMatmul.TiltGains
