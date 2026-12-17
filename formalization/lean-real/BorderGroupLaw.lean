import BorderSafe
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
namespace ThinMatmul.Border.Dyad
open Refresh Real
variable {r ℓ B P j : ℕ} {groups : List ℕ} {z : Fin 3 → ℝ} {C : ℝ}
variable {H : ℕ → Box} {V W : Box} {l : Script} {v : Box}
variable {t : Track l.length} {I : Type}

theorem congr_fixed (l : Script) (f g : List Bool → ℝ)
    (h : ∀ b : List Bool, b.length = l.length → f b = g b) :
    fixed l f = fixed l g := by
  induction l generalizing f g with
  | nil => exact h [] rfl
  | cons a l ih =>
    rcases a with ⟨p,y⟩
    rw [fixed,fixed,ih (fun w => f (false::w)) (fun w => g (false::w))
      (fun w hw => h _ (by simp [hw])),ih (fun w => f (true::w)) (fun w => g (true::w))
      (fun w hw => h _ (by simp [hw]))]

theorem Climb.Plays.law (g : Climb.Plays r l v t) (x : Fin 3)
    (z : Fin 3 → ℝ) (C : ℝ) (ℓ j : ℕ) (F : Test) :
    totalWeight ((t.run x).selected (keep z C ℓ j x l)) (fun b =>
      (t.run x).prob b * F ((t.run x).output b) ((t.run x).score b)) =
    fixed l (fun w => if keep z C ℓ j x l w then
      F (Refresh.output x l w) (fun i => score i x l w) else 0) := by
  let f := fun b => if keep z C ℓ j x l b then F ((t.run x).output b) ((t.run x).score b) else 0
  refine Eq.trans ?_ (((g.sync x).expect f).trans (congr_fixed _ _ _ ?_))
  · rw [Series.selected,totalWeight.filter]
    exact totalWeight.eq _ (fun b _ => by
      change (if keep z C ℓ j x l b then _ else 0) = (t.run x).prob b * f b
      simp [f,mul_ite])
  intro b len
  have e := (g.sync x).live b len
  have k : keep z C ℓ j x l (erase x l b) = keep z C ℓ j x l b := by
    exact Bool.eq_iff_iff.mpr (by simp [kept,Good,erase_score,erase_swap])
  have o : (t.run x).output (erase x l b) = Refresh.output x l b :=
    (g.output x _ (((t.run x).policy ℚ).lengths _ _ e)).trans (erase_output ..)
  have d : (t.run x).score (erase x l b) = (fun i => score i x l b) :=
    funext fun i => ((g.sync x).score_eq _ e i).2.trans (erase_score ..)
  unfold f
  rw [k,o,d]

namespace Budget
variable (a : Budget r ℓ groups z C H V W B P)
include a

theorem pitch_cap (hj : j ∈ groups) (len : l.length = j*r) (g : Climb.Plays r l v t)
    (U : Stack I) (o : I → Fin 3) (cap : ∀ i ∈ U.keys, ∀ k,
      logb 2 (U.dots i k)+ (quota z C ℓ j k + 3) ≤ B) :
    (a.build hj len g).Fits U o B := by
  intro i hi fund b hb k
  have guard := a.secure hj len g (o i) b hb
  have pos := guard.pos_out fund k
  have e := Grid.coarse (guard.delivery fund k)
  have x := logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (Nat.cast_pos.mpr (guard.delivery fund k)) e.2
  change _ ≤ logb 2 (2*((t.run (o i)).coarse (U.dots i) (H j) b k:ℝ)) at x
  rw [logb_mul (by norm_num) (by positivity),
    show logb 2 2 = 1 by unfold logb; exact div_self (by linarith [binary_floor])] at x
  have score_bound : (t.run (o i)).score b k ≤ quota z C ℓ j k :=
    ((g.sync (o i)).score_eq b guard.live k).2.le.trans ((kept.mp (List.mem_filter.mp hb).2) k).1
  exact x.trans (by linarith only [(abs_le.mp (guard.increment fund k)).2,score_bound,cap i hi k])

theorem pitch_next (hj : j ∈ groups) (len : l.length = j*r) (g : Climb.Plays r l v t)
    (U : Stack I) (o : I → Fin 3) (tail : List ℕ) 
    (cap : ∀ i ∈ U.keys, ∀ k, logb 2 (U.dots i k)+span z C ℓ (j::tail) k ≤ B) :
    let p := a.build hj len g
    p.Fits U o B ∧ ∀ j' ∈ (p.result U o B).keys, ∀ k,
      logb 2 ((p.result U o B).dots j' k)+span z C ℓ tail k ≤ B := by
  let p := a.build hj len g
  have gap (i) (hi : i ∈ U.keys) (k) :
      logb 2 (U.dots i k)+(quota z C ℓ j k + 3)+span z C ℓ tail k ≤ B := by
    simpa [span,add_assoc] using cap i hi k
  have fit := a.pitch_cap hj len g U o (fun i hi k => by
    have nn : 0 ≤ span z C ℓ tail k := List.sum_nonneg fun b hb => by
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hb
      linarith [a.quota_pos u k]
    linarith only [gap i hi k,nn])
  refine ⟨fit,?_⟩
  intro j' hit k
  obtain ⟨⟨i,b⟩,e,rfl⟩ := ((p.packet U o B).hit _ _ _).mp hit
  obtain ⟨hi,hb⟩ := ((p.packet U o B).edge U i b).mp e
  obtain ⟨fund,hb⟩ := (p.paths U o i b).mp hb
  have guard := a.secure hj len g (o i) b hb
  change logb 2 (Grid.lengths ((p.packet U o B).key (i,b)) k)+_ ≤ _
  rw [fit.key i hi b fund hb]
  have score_bound : (t.run (o i)).score b k ≤ quota z C ℓ j k :=
    ((g.sync (o i)).score_eq b guard.live k).2.le.trans ((kept.mp (List.mem_filter.mp hb).2) k).1
  change logb 2 ((t.run (o i)).coarse (U.dots i) (H j) b k)+_ ≤ _
  linarith only [(abs_le.mp (guard.increment fund k)).2,score_bound,gap i hi k]

end Budget
end ThinMatmul.Border.Dyad
