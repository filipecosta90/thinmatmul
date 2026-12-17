import BorderPairClosed

/-! Composition of reference laws. The intermediate state records the
current output and the sum of all gains. -/
set_option autoImplicit false
set_option maxHeartbeats 980000
noncomputable section
namespace ThinMatmul.Border.Paired
open Tail (Mark)

def view (i : Fin 3) : Mark := if i=0 then none else some (decide (i=2))
theorem view_aim (x : Mark) : view (Global.aim x) = x := by
  rcases x with _|(_|_) <;> rfl

theorem aim_view (i : Fin 3) : Global.aim (view i) = i := by
  fin_cases i <;> rfl

def evolve (M : Model) (c : List Tail.Move) : Model :=
  fun f => M (fun i x => Tail.run (1/2) c (fun w =>
    f (Global.aim (finishAt (view i) c w)) (x + fun k => bits k (view i) c w)))

theorem evolve_nil (M : Model) : evolve M [] = M := by
  funext f
  apply congrArg M
  funext i x
  change f (Global.aim (view i)) (x + (0 : Gains)) = f i x
  rw [aim_view,add_zero]

theorem finishAt_append (x : Mark) (a b : List Tail.Move) (w v : List Bool) (len : w.length=a.length) :
    finishAt x (a++b) (w++v) = finishAt (finishAt x a w) b v := by
  induction a generalizing x w with
  | nil => simp at len;subst w;rfl
  | cons m a ih =>
    cases w with
    | nil => simp at len
    | cons h w => exact ih _ _ (Nat.succ.inj len)

theorem bits_append (i : Fin 3) (x : Mark) (a b : List Tail.Move) (w v : List Bool)
    (len : w.length=a.length) :
    bits i x (a++b) (w++v) = bits i x a w+bits i (finishAt x a w) b v := by
  induction a generalizing x w with
  | nil => simp at len;subst w;simp [finishAt,bits]
  | cons m a ih =>
    cases w with
    | nil => simp at len
    | cons h w => simp only [List.cons_append,finishAt,bits,ih _ _ (Nat.succ.inj len),add_assoc]

private theorem run_eq (a : List Tail.Move) (f g : Tail.Test)
    (h : ∀ w : List Bool, w.length=a.length → f w=g w) :
    Tail.run (1/2) a f=Tail.run (1/2) a g := by
  induction a generalizing f g with
  | nil => exact h [] rfl
  | cons m a ih =>
    rw [Tail.run,Tail.run]
    refine congrArg₂ (·+·) (congrArg (_*·) (ih _ _ ?_)) (congrArg (_*·) (ih _ _ ?_))
    · intro w hw
      exact h _ (congrArg Nat.succ hw)
    intro w hw
    exact h _ (congrArg Nat.succ hw)

theorem run_append (a b : List Tail.Move) (f : Tail.Test) :
    Tail.run (1/2) (a++b) f =
      Tail.run (1/2) a (fun w => Tail.run (1/2) b (fun v => f (w++v))) := by
  induction a generalizing f with
  | nil => rfl
  | cons m a ih =>
    rw [List.cons_append,Tail.run,Tail.run,ih,ih]
    rfl

theorem evolve_append (M : Model) (a b : List Tail.Move) :
    evolve M (a++b)=evolve (evolve M a) b := by
  funext f
  apply congrArg M
  funext i x
  simp only [run_append,view_aim]
  apply run_eq
  intro w len
  apply run_eq
  intro v _
  rw [finishAt_append _ _ _ _ _ len]
  congr 1
  funext j
  simp only [Pi.add_apply,bits_append _ _ _ _ _ _ len,add_assoc]

end ThinMatmul.Border.Paired
