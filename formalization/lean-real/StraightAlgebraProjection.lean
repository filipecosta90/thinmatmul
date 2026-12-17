import StraightAlgebraLabels

/-! Materialize every coordinate of every path scale and its projection
matrix. The trace records integer multiplications and accumulations. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace ThinMatmul.BudgetTransfer.AlgebraDots
open IntegralAlgebra SmoothOrders GradedExpansion WindowPower Layer StoppedList
variable {m b h P t r I x y k n : ℕ} {S J : Type}
    (a : Unpadded.Layout J S) (fs : List (Step (E m) S P))
    (bs : List (Band S ℚ)) (ports : Ports J S (E m) I x y k r t) (n : ℕ) (γ : ℚ)

local notation "D" => data a fs bs ports n γ
local notation "d" => Fourier.rank (orders m)

def projections (j : Fin ((D).wires fs.length).length) :=
  let X := compile (tower m).D (read a fs bs ports n γ j)
  save fun i => save (matrix (constants (tower m).D) X i)

theorem projection_eq (j : Fin ((D).wires fs.length).length) :
    projections a fs bs ports n γ j =
      fun i l => (tower m).D.coord i ((D).scalar fs.length j * (tower m).D.base l) := by
  funext i l
  simp only [projections,save_eq,coordinate_eq,matrix_eq]

theorem projection_network (j : Fin ((D).wires fs.length).length) :
    BatchBuilder.Cells.mult (tower m).D ((D).scalar fs.length j) =
      Dense.network (Schedule.fin (d)) (Schedule.fin (d)) (List.nodup_finRange _)
        (List.nodup_finRange _) (projections a fs bs ports n γ j) := by
  rw [projection_eq]; rfl

def width (b h steps t : ℕ) := (steps*t+1)*(b+2*h)+h+1

theorem projection_safe (hm : 0 < m) (size : m ≤ 2^h)
    (small : ∀ f ∈ fs, EdgeBits m b f)
    (j : Fin ((D).wires fs.length).length) :
    let xs := read a fs bs ports n γ j
    let T := constants (tower m).D
    let e := width b h fs.length t
    (∀ x ys, x::ys <:+ xs → Limits T (coordinates (tower m).D x) (compile (tower m).D ys) e) ∧
    (∀ i l, ∀ z : List ℤ, z.Sublist (dot (T i l) (compile (tower m).D xs)) → z.sum.natAbs < 2^e) := by
  intro xs T e
  obtain ⟨len,g⟩ := read_small a fs bs ports n γ small j
  have le := Nat.mul_le_mul_right (b+2*h) len
  constructor
  · intro x ys sub
    refine limits_mono (safe_tail hm size xs g x ys sub) ?_
    unfold xs e width
    omega
  · intro i l z sub
    have q : narrow (compile (tower m).D xs) (xs.length*(b+2*h)) := by
      rw [compile_eq]
      exact height hm size xs g
    have u : narrow (T i l) 0 := fun w => tower_product _ i l w
    refine (dot_bound _ _ u q ((rank_bound hm).trans size) z sub).trans_lt ?_
    apply Nat.pow_lt_pow_right (by decide)
    unfold xs e width
    omega

def projectionWork (j : Fin ((D).wires fs.length).length) :=
  let xs := read a fs bs ports n γ j
  work (tower m).D xs + ((List.finRange (d)).map fun i =>
    ((List.finRange (d)).map fun l => 2*(dot (constants (tower m).D i l) (compile (tower m).D xs)).length).sum).sum

def arithmetic := ((List.finRange ((D).wires fs.length).length).map
  (projectionWork a fs bs ports n γ)).sum

def perProduct (a : ℕ) := a*(a*(2*a)+2*a)

private theorem sum_le {X : Type} (l : List X) (f : X → ℕ) (u : ℕ)
    (bound : ∀ x ∈ l, f x ≤ u) : (l.map f).sum ≤ l.length*u := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (ih fun z h => bound z (List.mem_cons_of_mem _ h))
      (bound x List.mem_cons_self)

theorem arithmetic_le (small : ∀ f ∈ fs, EdgeBits m b f) :
    arithmetic a fs bs ports n γ ≤ ((D).wires fs.length).length *
      ((fs.length*t+2)*perProduct (d)) := by
  refine (sum_le _ _ _ ?_).trans_eq (by rw [List.length_finRange])
  intro j _
  have len := (read_small a fs bs ports n γ small j).1
  simp only [projectionWork,work_eq,dot,List.length_map,List.length_finRange,
    List.map_const',List.sum_replicate_nat]
  rw [show fs.length*t+2 = (fs.length*t+1)+1 by omega,Nat.succ_mul (fs.length*t+1)]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ len)
    (Nat.mul_le_mul_left _ (Nat.le_add_right ..))

theorem wire_bound :
    ((D).wires fs.length).length ≤ r * ((P+1)^t)^fs.length := by
  apply Data.count
  generalize fs.length = j
  intro s
  induction j generalizing s with
  | zero => simp [Plan.expand]
  | succ j ih =>
    rw [Plan.expand]
    split
    · exact Nat.one_le_pow _ _ (by positivity)
    rw [List.length_flatMap,pow_succ']
    apply le_trans (sum_le _ _ _ (fun e _ => (List.length_map _).le.trans (ih _)))
    apply Nat.mul_le_mul_right
    refine (List.length_filter_le ..).trans_eq ?_
    simp [ScanCircuit.words_length,Plan.letters]

end ThinMatmul.BudgetTransfer.AlgebraDots
