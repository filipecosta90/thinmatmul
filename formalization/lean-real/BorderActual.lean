import BorderSteps
/-! Assemble all groups in reverse order to set the exact polynomial
dimensions, then verify every reached grid state in forward order. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace ThinMatmul.Border.Dyad
open scoped Classical
open Refresh Real
variable {r ℓ B P : ℕ} {groups : List ℕ} {z : Fin 3 → ℝ} {C : ℝ}
variable {H : ℕ → Box} {V W u : Box}

theorem Budget.construct (a : Budget r ℓ groups z C H V W B P)
    (pos : ∀ i, 0 < u i) (base : dim u = r)
    (js : List ℕ) (sub : ∀ j ∈ js, j ∈ groups)
    (ys : List (Fin 3)) (len : ys.length = js.sum*r) :
    ∃ (v : Box) (path : March v u),
      (∀ i, 0 < v i) ∧ dim v = r*2^js.sum ∧
      path.length = js.length ∧ path.peak ≤ P ∧
      (∀ {I : Type} (U : Stack I) (o : I → Fin 3),
        (∀ i ∈ U.keys, ∀ k, logb 2 (U.dots i k) + span z C ℓ js k ≤ B) → path.Fits B U o) ∧
      ∀ t x o, path.ideal W t o x =
        chance r ℓ z C H W js t o x ((rates r js.sum).zip ys) := by
  induction js generalizing ys with
  | nil =>
    refine ⟨u,.done,pos,by simp [base],rfl,Nat.zero_le _,fun _ _ _ => trivial,?_⟩
    intro t x o
    simp [March.ideal,chance,rates,fixed,accept];split <;> simp_all
  | cons j js ih =>
    rw [List.sum_cons] at len
    have hj := sub j (by simp)
    have tail : ∀ k ∈ js, k ∈ groups := fun k h => sub k (List.mem_cons_of_mem _ h)
    have hy : (ys.drop (j*r)).length = js.sum*r := by
      rw [List.length_drop,len,Nat.add_mul];omega
    obtain ⟨v,path,old,price,time,cost,fits,run⟩ := ih tail _ hy
    have sl : (ys.take (j*r)).length = (rates r j).length := by
      rw [List.length_take,len,Nat.add_mul,Dyad.length,min_eq_left (by omega)]
    have g := Climb.dyadic a.steps j (2^js.sum)
    obtain ⟨t,g,start⟩ := g.plan a.steps _ sl v old price
    let l := (rates r j).zip (ys.take (j*r))
    have count : l.length = j*r := by simp [l,List.length_zip,sl,Dyad.length]
    let d := a.build hj count g
    refine ⟨t.v 0,.push d path,t.pos _ (by omega),?_,?_,?_,?_,?_⟩
    · rw [start,List.sum_cons,pow_add,mul_assoc]
    · rw [March.length,time,List.length_cons]
    · rw [March.peak]
      exact max_le ((expense_bound (H j)).trans
        (by simpa only [volume,Nat.mul_assoc] using a.order j hj)) cost
    · intro I U o cap
      obtain ⟨f,next⟩ := a.pitch_next hj count g U o js cap
      exact ⟨f,fits _ _ next⟩
    intro k x o
    rw [List.sum_cons,split_script r j js.sum ys len,joint js _ _ count,March.ideal]
    change (if Requires (fun i => (H j i)^2) k x then _ else _) = _
    split
    · next _ =>
      refine (g.law o z C ℓ j (fun y d => path.ideal W (k+1) y (x+d))).trans ?_
      exact congr_fixed _ _ _ (fun b _ => by simp only [run,l])
    · rfl

end ThinMatmul.Border.Dyad
