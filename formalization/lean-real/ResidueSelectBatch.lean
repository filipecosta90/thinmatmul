import ResidueSelect

/-! Evaluate all selected coefficients across an arbitrary destination
schedule. The table is shared. Keep the order of steps, destinations,
and edges, including repetitions. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 6000
namespace ThinMatmul.IntegralAlgebra.Modular.Expr.Select
open BudgetTransfer.AlgebraDots (coordinates)
variable {M h P : ℕ} {hm : 0 < M} {S : Type}
variable {fs : Moves M S} {gs : StepList hm S P}

theorem shear_length (h p : ℕ) (dir : Bool) {l : Axes hm} (a : Initial.Replay.Decisions l) :
    (shear h p dir a).length = l.length := by
  induction a with
  | nil => rfl
  | cons _ _ ih =>
    rw [shear]
    erw [List.length_append,List.length_map,ih]
    rfl

theorem program_length (h : ℕ) {l : Axes hm} (a : Initial.Replay.Decisions l) :
    (program h a).length = 2 + 6*l.length := by
  simp only [program,phase,List.length_append,List.length_cons,List.length_nil,shear_length]
  omega

def selected (fs : Moves M S) (rs : List S) : Wires M S :=
  fs.flatMap fun f => rs.flatMap f

def expected (gs : StepList hm S P) (rs : List S) :=
  (IntegralLayers.cleared gs).flatMap fun g => rs.flatMap fun i => edges (g i)

private theorem join {A B : Type} {R : A → B → Prop} {x x' : List A} {y y' : List B}
    (u : List.Forall₂ R x y) (v : List.Forall₂ R x' y') : List.Forall₂ R (x++x') (y++y') := by
  induction u with
  | nil => exact v
  | cons e _ ih => exact .cons e ih

theorem Emits.ordered (a : Emits hm h fs gs) (rs : List S) :
    List.Forall₂ (Named hm h) (selected fs rs) (expected gs rs) := by
  unfold Emits at a
  unfold selected expected
  generalize IntegralLayers.cleared gs = ys at a ⊢
  induction a with
  | nil => exact .nil
  | cons v _ ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    refine join ?_ ih
    clear ih
    induction rs with
    | nil => exact .nil
    | cons i l ih => exact join (v i) ih

theorem Emits.count (a : Emits hm h fs gs) (rs : List S) :
    (selected fs rs).length ≤ fs.length * (rs.length*(P+1)) := by
  have eq : fs.length = (IntegralLayers.cleared gs).length := List.Forall₂.length_eq a
  rw [(a.ordered rs).length_eq,eq]
  unfold expected
  induction IntegralLayers.cleared gs with
  | nil => simp
  | cons g rest ih =>
    rw [List.length_cons,Nat.succ_mul,add_comm (_*_),
      List.flatMap_cons,List.length_append]
    refine Nat.add_le_add ?_ ih
    clear ih
    induction rs with
    | nil => simp
    | cons i rs ih =>
      rw [List.length_cons,Nat.succ_mul,add_comm (_*_),List.flatMap_cons,List.length_append]
      exact Nat.add_le_add (Nat.succ_le_succ (g i).fit) ih

def values (hm : 0 < M) (h : ℕ) (fs : Moves M S) (rs : List S) :=
  let xs := selected fs rs
  let rows := batch hm (M*(3*h)) (xs.map Prod.snd)
  (xs.map Prod.fst).zip rows

def evalCost (hm : 0 < M) (h : ℕ) (fs : Moves M S) (rs : List S) :=
  batchCharge hm (axisSize M h+1) (M*(3*h)) ((selected fs rs).map Prod.snd)

theorem Emits.evaluate (a : Emits hm h fs gs) (rs : List S) :
    values hm h fs rs = (expected gs rs).map (fun u => (u.1,coordinates (tower M).D u.2)) ∧
    evalCost hm h fs rs ≤ Digits.setupPrice M +
      fs.length * (rs.length*(P+1)) * cap (axisSize M h+1) := by
  have b := a.ordered rs
  have prep : ∀ {xs : Wires M S} {ys : List (S × E M)}, List.Forall₂ (Named hm h) xs ys →
      xs.map Prod.fst = ys.map Prod.fst ∧
      List.Forall₂ (Answers hm (M*(3*h))) (xs.map Prod.snd) (ys.map Prod.snd) ∧
      ∀ e ∈ xs.map Prod.snd, e.size ≤ axisSize M h+1 := by
    intro xs ys v
    induction v with
    | nil => exact ⟨rfl,.nil,by simp⟩
    | @cons x y xs ys p _ ih =>
      simp only [List.map_cons]
      exact ⟨by rw [p.1,ih.1],.cons p.2.2 ih.2.1,List.forall_mem_cons.mpr ⟨p.2.1,ih.2.2⟩⟩
  obtain ⟨eq,ok,sz⟩ := prep b
  obtain ⟨v,_,bill⟩ := batch_le hm (by unfold axisSize;omega)
    (by unfold axisSize;omega) ok sz
  constructor
  · simp only [values,v,eq]
    induction expected gs rs with
    | nil => rfl
    | cons e es ih =>
      simp only [List.map_cons,List.zip_cons_cons,ih]
  · rw [List.length_map] at bill
    exact bill.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (a.count rs)) _)

end ThinMatmul.IntegralAlgebra.Modular.Expr.Select
