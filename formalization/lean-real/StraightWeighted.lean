import StraightCoordinateMachine

namespace ThinMatmul.BatchBuilder
open Lean.Grind Transpose GroupedRect IntegerGates MultiTensor ScanCircuit Copies
open CoordinateBatchHeight (dense coefficient Small)
variable {I O : Type} {a b r t : Nat}

section
variable (W : Fin t → Fin a → Int)

def linear (j : Fin t) := Dense.network (Schedule.fin a) Dense.one
  (List.nodup_finRange _) (by decide) (fun _ => W j)

/-- Each weighted output receives a fresh port. Its inputs may repeat
arbitrary ports of the original lifted network. -/
def stack : List (Fin t) → {O : Type} → (P : Network Int I O) → (Fin t → Fin a → O) →
    (Fin t → O) → Network Int I (Fin t)
  | [], _, P, _, out => Bank.ports P (Schedule.fin t) (List.nodup_finRange _) out
  | i::l, _, P, f, out =>
    stack l (Bank.graft P (linear W i) (f i)) (fun j => Sum.inl ∘ f j)
      (fun j => if j = i then .inr () else .inl (out j))

theorem stack_spec (safe : ∀ j i, (W j i).natAbs ≤ 2^b) (l : List (Fin t))
    (P : Network Int I O) (f : Fin t → Fin a → O) (out : Fin t → O)
    (h : Bounded P.gates b) :
    let N := stack W l P f out
    N.outputs.entries = List.finRange t ∧ Bounded N.gates b ∧
      N.cost ≤ P.cost + 2*(l.length*(2*a)) := by
  induction l generalizing O with
  | nil => exact ⟨rfl,h,Nat.le_add_right ..⟩
  | cons i l ih =>
    have lim : Bounded (linear W i).gates b := dense _ _ _ _ _ (fun _ => safe i)
    rw [stack]
    obtain ⟨ord,bound,cost⟩ := ih _ _ (fun j => if j = i then .inr () else .inl (out j))
      (MergeBatchHeight.graft P (linear W i) (f i) h lim)
    refine ⟨ord,bound,Nat.le_trans cost ?_⟩
    rw [Bank.graft_cost,List.length_cons,Nat.succ_mul l.length,linear]
    erw [Dense.cost,Schedule.size_fin,show Dense.one.size = 1 from rfl]
    omega

theorem stack_eval (l : List (Fin t)) (P : Network Int I O) (f : Fin t → Fin a → O)
    (out : Fin t → O) (x : I → Int) (j : Fin t) :
    (stack W l P f out).eval x j =
    if j ∈ l then (linear W j).eval (P.eval x ∘ f j) () else P.eval x (out j) := by
  induction l generalizing O with
  | nil => rw [ite_eq_right (List.not_mem_nil : j ∉ ([] : List (Fin t)))];rfl
  | cons i l ih =>
    rw [stack,ih]
    have old : (Bank.graft P (linear W i) (f i)).eval x ∘ (Sum.inl ∘ f j) = P.eval x ∘ f j :=
      funext (fun _ => Bank.old ..)
    rw [old]
    by_cases e : j = i
    · subst i
      simp [Bank.fresh]
    simp [e,Bank.old]
end

namespace Cells
universe w
variable {A : Type w} [CommRing A] [DecidableEq I] (D : Coordinates Int A a)
    (P : Network A (Fin r) I) (p : Fin t → Fin r) (c : Fin t → A) (s : Fin t → Int)

def weights (j : Fin t) (i : Fin a) := D.coord D.index (c j * D.base i)*s j

def lastRows :=
  let V := lift D P.transpose
  stack (weights D c s) (List.finRange t) V.N
    (fun j => V.row (P.transpose.output (p j))) (fun _ => V.zero)

theorem lastRows_eval (x : I → Int) (j : Fin t) :
    (lastRows D P p c s).eval x j =
      D.coord D.index (c j*P.transpose.eval (D.embed ∘ x) (p j))*s j := by
  rw [lastRows,stack_eval,ite_eq_left (List.mem_finRange _),linear]
  erw [Dense.correct,CoordinateBatch.shift,sum_mul]
  apply congr_sum
  intro i _
  rw [Function.comp_apply,lift_eval]
  exact Int.mul_right_comm _ _ _

def decode := (lastRows D P p c s).transpose

theorem decode_spec
    (constants : ∀ i j k, (D.coord i (D.base j * D.base k)).natAbs ≤ 1)
    (one : ∀ i, (D.coord i 1).natAbs ≤ 1) (okP : Small D P.gates b)
    (hc : ∀ j i, (D.coord i (c j)).natAbs ≤ 2^b)
    (hs : ∀ j, (s j).natAbs ≤ 1) :
    let N := decode D P p c s
    Bounded N.gates (b+a) ∧
      N.cost ≤ (P.cost+P.outputs.size)*(10*a^2)+2*(t*(2*a))+t ∧
      ∀ X i, N.eval X i = sumOn (List.finRange t) (fun j =>
        D.coord D.index (c j*P.eval (basis (p j)) i)*s j * X j) := by
  obtain ⟨bound,cost⟩ := lift_cost D constants one P.transpose (CoordinateBatchHeight.transpose D _ okP)
  have small (j i) : (weights D c s j i).natAbs ≤ 2^(b+a) := by
    rw [weights,Int.natAbs_mul]
    exact Nat.le_trans (Nat.mul_le_mul (coefficient D constants _ (hc j) _ _) (hs j))
      (Nat.le_of_eq (Nat.mul_one _))
  let V := lift D P.transpose
  let N := lastRows D P p c s
  obtain ⟨order,safe,price⟩ := stack_spec (weights D c s) small (List.finRange t) V.N
    (fun j => V.row (P.transpose.output (p j))) (fun _ => V.zero) bound
  refine ⟨MergeBatchHeight.trans N safe,?_,?_⟩
  · have e := P.cost_transpose
    have le := Nat.mul_le_mul_right (10*a^2)
      (show P.transpose.cost ≤ P.cost + P.outputs.size by omega)
    have out : N.outputs.size = t := by rw [Schedule.size,show N.outputs.entries = _ from order,
      List.length_finRange]
    rw [List.length_finRange] at price
    have hw : N.cost ≤ V.N.cost + 2*(t*(2*a)) := price
    have h := Nat.le_trans cost le
    change V.N.cost ≤ _ at h
    have := N.cost_transpose
    change N.transpose.cost ≤ _
    omega
  · intro X i
    rw [decode,Network.transpose_apply,show (lastRows D P p c s).outputs.entries = _ from order]
    apply congr_sum
    intro j _
    rw [lastRows_eval,CoordinateBatch.embed_basis,Network.transpose_entry]

end Cells
end ThinMatmul.BatchBuilder
