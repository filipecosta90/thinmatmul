import TiltDirectList
import AddressFirst

/-! Build one concrete bank for the ordinary input list. All scale gates
come from stored X rows, since tuple loading and bank redirection
only use register addresses and zero. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5900

namespace ThinMatmul.BudgetTransfer.Flat.Data
open ShortListScale IntegralLayers IntegralAlgebra IntegralList
open GroupedCopies WindowPower StoppedList
open PowerDigits (wire block tensor)
variable {I x y k m n q t d C M : ℕ} (a : Data I x y k m)

open GroupedRect GroupedRect.Combine
open BoundedBank (Allowed)
open Transpose ScanCircuit FiniteFormula

def preCost := I*(x*y) + a.layout.orig.size * Unpadded.overhead a.P a.X.length a.D

variable {ok : E m → Prop}
  (allowed : ∀ f ∈ a.X, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, ok e.2)

def single_left (pad : a.layout.slots.size ≤ a.layout.orig.size*a.D) :
    {N : Network (E m) (Input I x y) (Fin a.s) //
      N.cost ≤ a.preCost ∧ Allowed ok N.gates ∧
      ∀ X i, N.eval X i = sumOn (blocks I x y).entries (fun j => a.leftMatrix i j * X j)} := by
  let L := blocks I x y
  let A := Addressed.Safe.start ok L blocks_nd
  let f := Unpadded.prefixNet a.layout a.X
  let load (X : Input I x y → E m) (j : Fin a.j) := ((a.key j).map X).getD 0
  have seen : ∀ j, A.Has (fun X => load X j) := by
    intro j
    unfold load
    cases a.key j with
    | none => exact A.nil
    | some i => exact Addressed.Safe.initial ok L blocks_nd i
  have safe : Allowed ok f.gates := Layer.Sparse.allowed ok a.layout.slots false _ allowed
  obtain ⟨B,bill,_,out⟩ := A.call f load seen safe
  let Y (X : Input I x y → E m) (i : Fin a.s) := f.eval (load X) i
  obtain ⟨N,cost,eval,clean⟩ := B.finish (Schedule.fin _) (List.nodup_finRange _) Y
    (fun i => out i)
  refine ⟨N,?_,clean,?_⟩
  · have e : A.N.cost = I*(x*y) := by
      change L.size + 0 = _
      simp [L,blocks]
    have h := Unpadded.base a.layout a.X pad a.X.length
    rw [List.take_length] at h
    rw [cost]
    exact bill.trans (Nat.add_le_add e.le h)
  intro X i
  have entry (j : Input I x y) : matrix N i j = a.leftMatrix i j := by
    have l : Unpadded.extend a.layout (load (basis j)) = PowerDigits.start a.layout a.key j := by
      funext u
      simp only [Unpadded.extend,PowerDigits.start,load]
      cases a.layout.atSlot u with
      | none => rfl
      | some v =>
        simp only [Option.bind_some]
        cases a.key v <;> simp [Transpose.basis,Transpose.put,eq_comm]
    rw [ScanCircuit.matrix,eval]
    dsimp only [Y,f]
    rw [Unpadded.prefix_eval,l]
    rfl
  rw [matrix_apply]
  have changeOrder : N.inputs.entries.Perm L.entries :=
    (List.perm_ext_iff_of_nodup N.inDistinct (show L.entries.Nodup from blocks_nd)).mpr
      (fun i => ⟨fun _ => L.covers i,fun _ => N.inputs.covers i⟩)
  refine (Panel.total_perm (fun j => matrix N i j * X j) changeOrder).trans ?_
  exact MultiTensor.congr_sum _ (fun j _ => by rw [entry])

def power_left (pad : a.layout.slots.size ≤ a.layout.orig.size*a.D) (t : ℕ) (ht : 0 < t) :
    {N : Network (E m) (Input (I^t) (x^t) (y^t)) (Fin (a.s^t)) //
      N.cost ≤ t*a.preCost*(max (I*(x*y)) a.s)^(t-1) ∧ Allowed ok N.gates ∧
      ∀ X i, N.eval X i = sumOn (blocks (I^t) (x^t) (y^t)).entries
        (fun j => (a.wideList t).extra i j * X j)} := by
  obtain ⟨L,cost,hl,ev⟩ := a.single_left allowed pad
  obtain ⟨N,bill,hn,h⟩ := PowerDigits.Compute.network_allowed (wire a.s)
    (block I x y) a.leftMatrix L hl ev t
  refine ⟨N,?_,hn,h⟩
  change N.cost ≤ (if t=0 then 1 else t*L.cost*
    (max (blocks I x y).size (Schedule.fin a.s).size)^(t-1)) at bill
  simp [blocks,ht.ne'] at bill
  exact bill.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cost))

local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))

def first_raw (pad : a.layout.slots.size ≤ a.layout.orig.size*a.D) (t : ℕ) (ht : 0 < t) (u v : ℕ) :
    {N : Network (E m) (Inputs u v (I^t) (x^t) (y^t))
        (Rows u v (I^t) (x^t) (y^t) (a.s^t)) //
      GroupedRect.Combine.First (a.wideList t) N ∧ Allowed ok N.gates ∧
      N.cost ≤ u*v*((I*(x*y))^t + 2*(t*a.preCost*(max (I*(x*y)) a.s)^(t-1)))} := by
  obtain ⟨L,cost,hl,ev⟩ := a.power_left allowed pad t ht
  obtain ⟨N,h,clean,bill⟩ := Addressed.first_network (u:=u) (v:=v) (ok:=ok)
    (a.wideList t) (2*((grid u v).entries.length * L.cost)) (by
      intro A ready
      obtain ⟨B,b,k,out⟩ := A.calls (grid u v).entries L (fun X p i => X (p,i))
        (fun p _ i => ready (p,i)) hl
      refine ⟨B,b,k,?_⟩
      intro p i
      refine Eq.mp (congrArg B.Has ?_) (out p ((grid u v).covers p) i)
      exact funext fun X => ev (fun j => X (p,j)) i)
  refine ⟨N,h,clean,bill.trans ?_⟩
  rw [show (grid u v).entries.length = u*v from grid_size ..,Nat.mul_add,
    Nat.mul_pow,Nat.mul_pow,Nat.mul_left_comm 2]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ cost)) _

end ThinMatmul.BudgetTransfer.Flat.Data
