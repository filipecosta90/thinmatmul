import WindowCoefficient
import RouteDense
import LiveNames

/-! A single executable dense digit in the routed vector program.
Both the source and the parent entries have explicit ordinal
numberings. No finite-type enumeration or coefficient choice is used. -/
set_option autoImplicit false
set_option cleanup.letToHave false
set_option maxHeartbeats 540000
namespace ThinMatmul.IntegralAlgebra.Recover
open VectorBranch LiveCap.Inventory
variable {m p b u v : ℕ} {hm : 0 < m} {X Y : Type}

theorem lift {x : K hm} (h : Bound b x) :
    (extension hm).h.map (integral hm x) = x ∧ Height (SmoothOrders.orders m) (integral hm x) b := by
  obtain ⟨z,rfl,h⟩ := h
  rw [integral_embed]
  exact ⟨rfl,h⟩

def digitMap (j : Y → X) (inj : Function.Injective j) (ys : List Y)
    (nd : ys.Nodup) (all : ∀ y, y ∈ ys) (small : ys.length ≤ p)
    (F : Y → X → K hm) (h : ∀ y x, Bound (2^b) (F y x)) :
    VectorBranch.Circuit hm p b X Y F := by
  let g := fun y x => integral hm (F y x)
  let f := Circuit.digit (hm:=hm) j ys small g
  have eq : (fun y x => (h y x).choose) = g := by
    funext y x
    exact (extension hm).inj ((h y x).choose_spec.1.trans (lift (h y x)).1.symm)
  refine ⟨j,inj,[f],?_,rfl,?_⟩
  · simpa only [Circuit.dense,eq] using (Circuit.dense j inj ys nd all small h).bits
  · simpa only [Circuit.dense,eq] using (Circuit.dense j inj ys nd all small h).correct

def serial (x : X ≃ Fin u) (y : Y ≃ Fin v) (le : v ≤ u) (room : u ≤ p)
    (F : Y → X → K hm) (h : ∀ y x, Bound (2^b) (F y x)) :
    VectorBranch.Circuit hm p b X Y F :=
  let j := fun z => x.symm (Fin.castLE le (y z))
  let ys := List.ofFn y.symm
  digitMap j (fun _ _ e => y.injective (Fin.ext (congrArg (@Fin.val u) (x.symm.injective e))))
    ys (List.nodup_ofFn.mpr y.symm.injective)
    (fun z => List.mem_ofFn.mpr ⟨y z,y.symm_apply_apply z⟩)
    (by rw [show ys.length = v from List.length_ofFn];exact le.trans room) F h

def boolSum {U : Bool → Type} (a : U false ≃ Fin u) (b : U true ≃ Fin v) :
    (Σ q, U q) ≃ Fin (u+v) :=
  let e : (Σ q, U q) ≃ Fin u ⊕ Fin v :=
    { toFun := fun ⟨q,x⟩ => match q with
        | false => .inl (a x)
        | true => .inr (b x)
      invFun := Sum.elim (fun i => ⟨false,a.symm i⟩) (fun j => ⟨true,b.symm j⟩)
      left_inv := by rintro ⟨q,x⟩;cases q <;> simp
      right_inv := by intro z;cases z <;> simp }
  e.trans finSumFinEquiv

open PackedBranch.Parallel
open PackedBranch (Job)
open VectorBranch.Routed (New Old)
variable {j : Job}
def before (z : Method (K hm) j) (w n : ℕ) :
    Old z.second z.n w n ≃ Fin (n * capacity z.second z.n w) :=
  pair (Equiv.refl _) (live z w)

def after (z : Method (K hm) j) (w : ℕ) (L : Bool → ℕ) :
    New z.second z.n w L ≃
     Fin (L false * cash z.second false z.n w + L true * cash z.second true z.n w) :=
  boolSum (pair (Equiv.refl _) (spent z false w)) (pair (Equiv.refl _) (spent z true w))

end ThinMatmul.IntegralAlgebra.Recover
