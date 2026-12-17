import ActualGains
import ZeroTilt
import ListGeometry
import RunLoans

/-! Identify each of the three scores with a sum on the actual
history used by the copy count. A rank may change which roots
exchange, but the scores do not depend on the rank. -/
namespace ThinMatmul.ActualGains
open RunClock ZeroTilt PackedHistory
open ThinMatmul.Dyadic (Pair)
open SingleRun (Trace)
noncomputable section

variable {n s : ℕ} {z : Pair → Bool} {c : Counts}

def axis (j : Fin 3) : Option Bool := if j = 0 then none else some (decide (j = 1))

def held (j : Fin 3) (p : Pair) (x y : List Batch) : ℝ :=
  ((heldCount j false x + heldCount j true y:ℕ):ℝ)*score p

def onTrace (j : Fin 3) (a : Trace s n 0) : ℝ :=
  ((pairs n).map fun p => held j p (a.plan p false) (a.plan p true)).sum

private theorem pair_identity (j : Fin 3) (p : Pair) (c : Counts) :
    let f := (cfg n z).rule p false
    let g := (cfg n z).rule p true
    let a := c.side (z p)
    let b := (f.step a).turn
    held j p [f.Y a,f.Z a] [g.Y b,g.Z b] = earn n z p c (axis j) := by
  have hy : min ((cfg n z).raw p false c.y) c.y ≤ c.y := min_le_right _ _
  have hz : min ((cfg n z).raw p false c.z) c.z ≤ c.z := min_le_right _ _
  have h : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases h with rfl|rfl|rfl <;> cases eq : z p <;>
    simp [held,heldCount,retained,Rule.Y,Rule.Z,Rule.step,Counts.side,Counts.turn,
      Config.rule,axis,earn,mix,mid,coord,total,eq,Nat.cast_sub hy,Nat.cast_sub hz] <;> ring

private theorem run_identity (j : Fin 3) (ps : List Pair) (nd : ps.Nodup)
    (w : State s c) (v : History ((cfg n z).batches ps c)) (g : Option Bool → ℝ) :
    (ps.foldl (fun a p => visit n z p a) ⟨c,g⟩).gain (axis j) =
      g (axis j) + (ps.map fun p => held j p
        ((cfg n z).logs ps w v p false).batches
        ((cfg n z).logs ps w v p true).batches).sum := by
  induction ps generalizing c g with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨i,k,r,t,v⟩ := v
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
    let d := cfg n z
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
        (d.logs (p::ps) w v₀ p true).batches = earn n z p c (axis j) := by
      simp only [v₀,Config.logs,Bool.false_eq_true,↓reduceIte]
      exact pair_identity j p c
    rw [List.foldl_cons,List.map_cons,List.sum_cons,h,e]
    refine (ih nd w₂ v (fun j => g j + earn n z p c j)).trans ?_
    exact add_assoc _ _ _

theorem trace_identity (hn : 257 ≤ n) (j : Fin 3) (v : History ((cfg n z).run s)) :
    onTrace j ((cfg n z).runTrace hn (by simp) s v) =
      (actual n s z (pairs n)).gain (axis j) := by
  have he : (cfg n z).route = (pairs n).reverse := SharpGains.itinerary_eq _ _
  have nodup : (cfg n z).route.Nodup := RunClock.no_repeat _ _ _
  have h := run_identity (z := z) j _ nodup (start s) v (fun _ => 0)
  rw [zero_add] at h
  rw [← List.sum_reverse,← List.map_reverse] at h
  conv_lhs at h => rw [he,List.foldl_reverse]
  conv_rhs at h => arg 1; arg 2; rw [he,List.reverse_reverse]
  exact h.symm


def Balanced (a : Trace s n 0) : Prop :=
  ∀ j, |onTrace j a - RunLoans.rate j * (n:ℝ) * s * Real.log 2| ≤
    2000*((s:ℝ)+n*Population.r n)

theorem scored (hn : 257 ≤ n) (good : near n s z)
    (v : History ((cfg n z).run s)) :
    Balanced ((cfg n z).runTrace hn (by simp) s v) := by
  intro j
  have e : RunLoans.rate j * (n:ℝ) * s * Real.log 2 = target n s (axis j) := by
    by_cases h : j = 0 <;> simp [RunLoans.rate,target,axis,h] <;> ring
  rw [trace_identity,e]
  exact good _

/-- The actual traces used by the exact copy computation meet all
nine gain estimates for a single choice of second moves. -/
theorem three (hn : 513 ≤ n) (d : ℕ) :
    ∃ z, let T := BudgetTransfer.traces hn d z
         Balanced T.a ∧ Balanced T.b ∧ Balanced T.c := by
  obtain ⟨z,g⟩ := balanced (show 4 ≤ n by omega)
  have h : 257 ≤ n := by omega
  exact ⟨z,scored h (g _) _,scored h (g _) _,scored h (g _) _⟩

end
end ThinMatmul.ActualGains

