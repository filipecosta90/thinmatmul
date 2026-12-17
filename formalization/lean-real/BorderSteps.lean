import BorderGroupLaw

/-! The exact fixed-toss event, including every funding check
and every group cutoff. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
namespace ThinMatmul.Border.Dyad
open Refresh
open scoped Classical
variable {r ℓ j : ℕ} {groups : List ℕ} {z : Fin 3 → ℝ} {C : ℝ}
variable {H : ℕ → Box} {V W : Box} {l : Script}

def accept (r ℓ : ℕ) (z : Fin 3 → ℝ) (C : ℝ) (H : ℕ → Box) (W : Box) :
    List ℕ → ℕ → Fin 3 → Gains → Script → List Bool → Prop
  | [], t, _, x, _, _ => Requires W t x
  | j::js,t,o,x,l,b =>
    let a := l.take (j*r)
    let w := b.take (j*r)
    Requires (fun i => H j i^2) t x ∧ Good z C ℓ j o a w ∧
    accept r ℓ z C H W js (t+1) (output o a w)
      (x+(fun i => score i o a w)) (l.drop (j*r)) (b.drop (j*r))

def chance (r ℓ : ℕ) (z : Fin 3 → ℝ) (C : ℝ) (H : ℕ → Box) (W : Box)
    (g : List ℕ) (t : ℕ) (o : Fin 3) (x : Gains) (l : Script) :=
  fixed l fun b => if accept r ℓ z C H W g t o x l b then 1 else 0

theorem fixed_zero (l : Script) : fixed l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons h _ ih => rcases h with ⟨p,y⟩; simp [fixed,ih]

theorem fixed_join (a b : Script) (f : List Bool → ℝ) :
    fixed (a++b) f = fixed a (fun w => fixed b (fun z => f (w++z))) := by
  induction a generalizing f with
  | nil => simp [fixed]
  | cons h _ ih =>
    rcases h with ⟨p,y⟩
    rw [List.cons_append,fixed,fixed,ih,ih]
    rfl

theorem joint (g : List ℕ) (a b : Script) (len : a.length = j*r) (t : ℕ)
    (o : Fin 3) (x : Gains) :
    chance r ℓ z C H W (j::g) t o x (a++b) =
    if Requires (fun i => H j i^2) t x then
      fixed a (fun w => if keep z C ℓ j o a w then
        chance r ℓ z C H W g (t+1) (output o a w)
          (x + (fun i => score i o a w)) b else 0)
    else 0 := by
  unfold chance
  rw [fixed_join]
  have ea : (a++b).take (j*r) = a := len ▸ List.take_left
  have eb : (a++b).drop (j*r) = b := len ▸ List.drop_left
  by_cases h : Requires (fun i => H j i^2) t x
  · rw [ite_eq_left h]
    apply congr_fixed
    intro w hw
    have n := hw.trans len
    have ta (v : List Bool) : (w++v).take (j*r) = w := n ▸ List.take_left
    have tb (v : List Bool) : (w++v).drop (j*r) = v := n ▸ List.drop_left
    by_cases e : Good z C ℓ j o a w
    · simp only [accept,ea,eb,ta,tb,h,e,kept,true_and,ite_true]
    simp only [accept,ea,eb,ta,tb,h,e,kept,false_and,and_false,ite_false,fixed_zero]
  simp [accept,h,fixed_zero]

theorem split_script (r j n : ℕ) (ys : List (Fin 3)) (len : ys.length = (j+n)*r) :
    (rates r (j+n)).zip ys =
    (rates r j).zip (ys.take (j*r)) ++ (rates r n).zip (ys.drop (j*r)) := by
  rw [Dyad.append]
  have eq : (ys.take (j*r)).length = (rates r j).length := by
    rw [List.length_take,len,Nat.add_mul,Dyad.length,min_eq_left (by omega)]
  conv_lhs => arg 2; rw [← List.take_append_drop (j*r) ys]
  exact List.zip_append eq.symm
end ThinMatmul.Border.Dyad
