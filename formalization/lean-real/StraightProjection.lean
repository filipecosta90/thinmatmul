import StraightWeighted

/-! Explicit integer networks for all three legs of a projected batch.
No arithmetic precision, height bounds, or proofs are inputs to the compiler. -/
namespace ThinMatmul.BatchBuilder
open IntegerGates (Bounded)
open CoordinateBatchHeight (Small Heights)
open Lean.Grind Transpose ScanCircuit GroupedRect GroupedRect.Combine
open IntegralList GroupedCopies FiniteFormula Copies
universe w
variable {A : Type w} [CommRing A] {d x y z r e u v a : Nat}

local instance : DecidableEq (Target d x y z).X :=
  inferInstanceAs (DecidableEq (Combine.Block d x y))

theorem ordered {I O : Type} {t : Nat} (W : Fin t → Fin a → Int)
    (l : List (Fin t)) (P : Network Int I O) (f : Fin t → Fin a → O) (out : Fin t → O) :
    (stack W l P f out).outputs.entries = List.finRange t := by
  induction l generalizing O with
  | nil => rfl
  | cons i l ih =>
    rw [stack]
    exact ih ..

variable {F : ListForm A (Target d x y z) r e}
  (D : Coordinates Int A a) (B : Batch F u v)

theorem decode_eval {t : Nat} {I : Type} [DecidableEq I] (P : Network A (Fin r) I)
    (p : Fin t → Fin r) (c : Fin t → A) (s : Fin t → Int) (X : Fin t → Int) (i : I) :
    (Cells.decode D P p c s).eval X i = sumOn (List.finRange t) (fun j =>
        D.coord D.index (c j * P.eval (basis (p j)) i) * s j * X j) := by
  rw [Cells.decode,Network.transpose_apply,Cells.lastRows,ordered]
  apply MultiTensor.congr_sum
  intro j _
  have h := Cells.lastRows_eval D P p c s (basis i) j
  rw [CoordinateBatch.embed_basis,Network.transpose_entry] at h
  exact congrArg (· * X j) h

def access : Keys d x y (e*a) → Keys d x y e × Fin a
  | .inl t => (.inl t,D.index)
  | .inr t => (.inr (major D.pos t),minor D.pos t)

theorem access_eq (F : ListForm A (Target d x y z) r e) (k : Keys d x y (e*a)) (p : Combine.Block d x y) :
    D.coord (access D k).2 (F.row (access D k).1 p) = (F.project D).row k p := by
  cases k with
  | inl t =>
    erw [F.project_row D]
    simp only [access,ListForm.factor,ListForm.first,CoordinateBatch.index_one,Int.one_mul] <;> rfl
  | inr t => rfl

def first_map : Network Int (Grid u v × Combine.Block d x y) (Grid u v × Keys d x y (e*a)) :=
  let L := Cells.lift D B.first
  Bank.ports L.N ((grid u v).pair (keys d x y (e*a)))
    (Dense.distinct_pair _ _ grid_nd keys_nd) (fun k =>
      L.row (B.first.output (k.1,(access D k.2).1)) (access D k.2).2)

def right_map : Network Int (Combine.Block d y z) (Fin (r*(a*a))) :=
  let L := Cells.lift D B.right
  let hp := Nat.mul_pos D.pos D.pos
  Bank.ports L.N (Schedule.fin (r*(a*a))) (List.nodup_finRange _) (fun w =>
    L.row (B.right.output (major hp w)) (minor D.pos (minor hp w)))

def source (w : Fin (r*(a*a))) := major (Nat.mul_pos D.pos D.pos) w
def digitL (w : Fin (r*(a*a))) := major D.pos (minor (Nat.mul_pos D.pos D.pos) w)
def digitR (w : Fin (r*(a*a))) := minor D.pos (minor (Nat.mul_pos D.pos D.pos) w)
def multiplier (w : Fin (r*(a*a))) := D.base (digitL D w) * D.base (digitR D w)
def coeff (F : ListForm A (Target d x y z) r e) (w : Fin (r*(a*a))) :=
  ListForm.factor D (digitL D w) (F.choose (source D w))

def project : Batch (F.project D) u v where
  first := first_map D B
  right := right_map D B
  decode := Cells.decode D B.decode (source D) (multiplier D) (coeff D F)
  first_ok X p k := by
    refine (Cells.lift_eval D B.first X (p,(access D k).1) (access D k).2).trans ?_
    erw [B.first_ok,D.sum]
    exact MultiTensor.congr_sum _ (fun j _ => by
      erw [Function.comp_apply,D.linear,access_eq D F]; rfl)
  right_ok X w := by
    refine (Cells.lift_eval D B.right X (source D w) (digitR D w)).trans ?_
    erw [B.right_ok,D.sum]
    exact MultiTensor.congr_sum _ (fun j _ => D.linear _ _ _)
  decode_ok X o := by
    rw [decode_eval]
    apply MultiTensor.congr_sum
    intro w _
    rw [CoordinateBatch.entry B,CommSemiring.mul_comm (multiplier D w)]
    rfl

private theorem bound {c m : Nat} (ha : 0 < a) :
    (c+m)*(10*a^2)+2*(r*(a*a)*(2*a))+r*(a*a) ≤ (c+r+m)*(20*a^3) := by
  have p := Nat.pow_le_pow_right ha (by decide : 2 ≤ 3)
  have l : (c+m)*(10*a^2) ≤ 10*((c+m)*a^3) := by
    rw [Nat.mul_left_comm (c+m)]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ p)
  have q : r*(a*a) ≤ r*a^3 := by rw [← Nat.pow_two]; exact Nat.mul_le_mul_left _ p
  have h : 2*(r*(a*a)*(2*a)) = 4*(r*a^3) := by
    rw [show 4=2*2 from rfl,Nat.pow_succ,Nat.pow_two]
    ac_rfl
  rw [Nat.mul_left_comm (c+r+m),Nat.add_mul _ _ (a^3),Nat.add_mul _ _ (a^3)]
  rw [Nat.add_mul _ _ (a^3)] at l
  omega


variable (constants : ∀ i j k, (D.coord i (D.base j * D.base k)).natAbs ≤ 1)
    (one : ∀ i, (D.coord i 1).natAbs ≤ 1)

include constants one in
theorem project_spec {L T O : Nat} (h : Heights D B L T O) :
    let E := project D B
    IntegerGates.Heights E (L+a) (T+a) (O+a) ∧
      E.first.cost ≤ B.first.cost*(10*a^2) ∧
      E.right.cost ≤ B.right.cost*(10*a^2) ∧
      E.decode.cost ≤ (B.decode.cost+r+d*(x*z))*(20*a^3) := by
  obtain ⟨cp,hp⟩ := Cells.lift_cost D constants one B.first h.1
  obtain ⟨cq,hq⟩ := Cells.lift_cost D constants one B.right h.2.1
  have hc (w : Fin (r*(a*a))) (i : Fin a) : (D.coord i (multiplier D w)).natAbs ≤ 2^O :=
    Nat.le_trans (constants i _ _) (Nat.two_pow_pos _)
  have hs (w) : (coeff D F w).natAbs ≤ 1 := by
    unfold coeff
    cases F.choose (source D w)
    · exact one _
    · exact Nat.le_refl _
  obtain ⟨cr,hr,_⟩ := Cells.decode_spec D B.decode (source D) (multiplier D) (coeff D F)
    constants one h.2.2 hc hs
  refine ⟨⟨cp,cq,cr⟩,hp,hq,Nat.le_trans hr ?_⟩
  have eq : B.decode.outputs.size = (blocks d x z).size :=
    MergeBatch.size_eq _ _ B.decode.outDistinct blocks_nd
  rw [eq,blocks,Schedule.size_pair,Schedule.size_fin,grid_size]
  exact bound D.pos

def projection {L T O : Nat} (constants : ∀ i j k, (D.coord i (D.base j * D.base k)).natAbs ≤ 1)
    (one : ∀ i, (D.coord i 1).natAbs ≤ 1) (h : Heights D B L T O) :
    {E : Batch (F.project D) u v //
      IntegerGates.Heights E (L+a) (T+a) (O+a) ∧
      E.first.cost ≤ B.first.cost*(10*a^2) ∧
      E.right.cost ≤ B.right.cost*(10*a^2) ∧
      E.decode.cost ≤ (B.decode.cost+r+d*(x*z))*(20*a^3)} :=
  ⟨project D B,project_spec D B constants one h⟩

end ThinMatmul.BatchBuilder
