import BorderSuccess
/-! One coarse root paid for entirely from copies of the current
three dots. The only probabilistic input is the successful mass of
the independent toss script. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ThinMatmul.Border.Dyad
open Refresh Real
open scoped Classical
universe u
variable {K : Type u} [Field K] {r ℓ B P : ℕ} {groups : List ℕ} {z : Fin 3 → ℝ}
variable {C : ℝ} {H : ℕ → Box} {V W : Box}

theorem monotone (l : Script) (ok : ∀ t ∈ l, 0 ≤ t.1 ∧ t.1 ≤ 1)
    (F G : List Bool → ℝ) (h : ∀ b : List Bool, b.length = l.length → F b ≤ G b) :
    fixed l F ≤ fixed l G := by
  induction l generalizing F G with
  | nil => exact h [] rfl
  | cons a l ih =>
    rcases a with ⟨p,y⟩
    have e : 0 ≤ p ∧ p ≤ 1 := ok (p,y) (by simp)
    have k := ih (fun t ht => ok t (List.mem_cons_of_mem _ ht))
    rw [fixed,fixed]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (k _ _ (fun b hb => h _ (by simp [hb]))) (sub_nonneg.mpr e.2))
      (mul_le_mul_of_nonneg_left (k _ _ (fun b hb => h _ (by simp [hb]))) e.1)

theorem Budget.prob (a : Budget r ℓ groups z C H V W B P)
    (o : Fin 3) (ys : List (Fin 3)) (len : ys.length = groups.sum*r) :
    goodMass z C r ℓ groups o ((rates r groups.sum).zip ys) ≤
      chance r ℓ z C H W groups 0 o (logs V) ((rates r groups.sum).zip ys) := by
  have length_eq : ((rates r groups.sum).zip ys).length = groups.sum*r := by
    simp [List.length_zip,len,Dyad.length]
  refine monotone _ ?_ _ _ ?_
  · intro t ht
    have e : t.1 ∈ rates r groups.sum := (List.of_mem_zip ht).1
    have two : (2:ℝ) ≤ r := by exact_mod_cast a.steps
    exact ⟨le_trans (by positivity) (bounds e).1,
      (bounds e).2.trans ((div_le_one (by linarith)).mpr (by linarith))⟩
  intro b hb
  split
  · next h =>
    have g := a.admits o b hb length_eq h [] groups rfl
    have ok : accept r ℓ z C H W groups 0 o (logs V) ((rates r groups.sum).zip ys) b := by
      simpa [output,score, show (fun _ : Fin 3 => (0:ℝ)) = (0:Gains) by rfl] using g
    rw [ite_eq_left ok]
  split <;> norm_num

theorem terms_le (v : Box) (pos : ∀ i, 0 < v i) (i : Fin 3) :
    v (i+2)+(v (i+1)-1) ≤ dim v := by
  have := pos 0
  have := pos 1
  have := pos 2
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  · change v 2 + (v 1-1) ≤ _
    unfold dim; omega
  · change v 0 + (v 2-1) ≤ _
    unfold dim; omega
  · change v 1 + (v 0-1) ≤ _
    unfold dim; omega

theorem play (a : Budget r ℓ groups z C H V W B P) (R : Tensor K)
    (n n' init : ℕ) (o : Fin 3) (ys : List (Fin 3))
    (len : ys.length = groups.sum*r)
    (likely : (2:ℝ)^(-(C*ℓ)) ≤ goodMass z C r ℓ groups o ((rates r groups.sum).zip ys))
    (terms : r*2^groups.sum*n ≤ init)
    (bound : (n':ℝ)+groups.length*March.cells B*P ≤ gamma^groups.length*n*(2:ℝ)^(-(C*ℓ))) :
    Deg (source R V init) (source R W n') := by
  let endp : Box := fun i => if i = 0 then r-1 else 1
  have pos (i) : 0 < endp i := by unfold endp; have := a.steps;split <;> omega
  have price : dim endp = r := by simp [endp,dim];have := a.steps;omega
  obtain ⟨v,path,vp,size,dt,peak,cap,law⟩ :=
    a.construct pos price groups (fun _ h => h) ys len
  have t := cap (March.seed V n) (fun _ => o) (fun _ _ i => a.cap i)
  refine path.pass R n n' init o V W pos a.initial t ?_ ?_
  · exact (Nat.mul_le_mul_right n ((terms_le v vp o).trans_eq size)).trans terms
  rw [dt,law]
  have nn := gamma_range.1
  exact (add_le_add (le_refl (n':ℝ)) (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr peak) (by positivity))).trans
    (bound.trans (mul_le_mul_of_nonneg_left (likely.trans (a.prob o ys len)) (by positivity)))

end ThinMatmul.Border.Dyad
