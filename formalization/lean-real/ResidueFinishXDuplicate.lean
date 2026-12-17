import ResidueFinishXReplay

/-! The same generator can emit the repeated packet in its physical
frame order, adding two numeric address components for the passive axes. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000
namespace ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
open IntegralLayers (coeffs Coeff)
variable {M h P : ℕ} {hm : 0 < M} {S T : Type}

private theorem relabel (k : S → T) {xs : Wires M S} {ys : List (S × E M)}
    (p : List.Forall₂ (Named hm h) xs ys) :
    List.Forall₂ (Named hm h) (rename k xs) (ys.map fun v => (k v.1,v.2)) := by
  induction p with
  | nil => exact .nil
  | cons e _ ih =>
    exact .cons ⟨congrArg k e.1,e.2⟩ ih

theorem repeat_emits {fs : Moves M S} {gs : StepList hm S P} (u : Emits hm h fs gs)
    (a : ℕ) : Emits hm h (fs.map (inner (S:=Fin a))) (Parallel.repeatSteps a gs) := by
  unfold Emits IntegralLayers.cleared at *
  unfold Parallel.repeatSteps
  rw [List.map_map]
  induction gs generalizing fs with
  | nil =>
    have e : fs = [] := List.eq_nil_of_length_eq_zero (List.Forall₂.length_eq u)
    subst fs
    exact .nil
  | cons g gs ih =>
    rw [List.map_cons] at u
    cases u with
    | cons v r =>
      refine .cons (fun z => ?_) (ih r)
      have b := relabel (Prod.mk z.1) (v z.2)
      simpa only [inner,Function.comp_def,IntegralLayers.Factor.cleared,Parallel.factor,edges,
        coeffs,Layer.Row.map,List.map_cons,List.map_map] using b

def replicated (a b : ℕ) (fs : Moves M S) :=
  (fs.map (inner (S:=Fin b))).map (inner (S:=Fin a))

def outerBook (a b : ℕ) (s : Schedule S) :=
  (Schedule.fin a).pair ((Schedule.fin b).pair s)

def tag {a b : ℕ} (f : S → List ℕ) (x : Fin a × Fin b × S) :=
  x.1.val :: x.2.1.val :: f x.2.2

theorem tag_inj {a b : ℕ} {f : S → List ℕ} (inj : Function.Injective f) :
    Function.Injective (tag (a:=a) (b:=b) f) := by
  intro x y e
  simp only [tag,List.cons.injEq] at e
  exact Prod.ext (Fin.ext e.1) (Prod.ext (Fin.ext e.2.1) (inj e.2.2))

def allot (hm : 0 < M) (h w t a b : ℕ) (xs : List (Part M)) :=
  print hm (h+t) (replicated a b (full hm h w t xs))
    (outerBook a b (schedule hm h xs)).entries (tag (code hm h xs))

theorem allot_eq (h w t a b : ℕ) (xs : List (Part M)) (l : Axes hm)
    [DecidableEq (SpareCopies.cells (h+1) l)]
    (u : Initial.Replay.Decisions l) (el : axes hm xs = l)
    {gs : StepList hm (SpareCopies.cells (h+1) l) P}
    (ok : Emits hm (h+t) (program h u ++ [normal M w t]) gs) :
    allot hm h w t a b xs =
      oracle (Parallel.repeatSteps a (Parallel.repeatSteps b gs))
        (outerBook a b (Layer.Layout.cellSchedule h l)).entries := by
  subst l
  have e : Emits hm (h+t) (full hm h w t xs) gs := by
    rw [full,body_eq hm _ _ u]
    exact ok
  have v := repeat_emits (repeat_emits e b) a
  rw [allot,replicated,print_eq v _ (tag_inj (code_injective hm h xs)),schedule_eq]

end ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
