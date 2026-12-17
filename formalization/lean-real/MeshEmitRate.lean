import MeshEmitWire
import TraceStored

/-! Bit charge of converting projected networks to signed lists.
It includes table scans for the merged output keys, integer scalar
lowering, first occurrence numbering and all temporary clear gates. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4900
set_option cleanup.letToHave false
namespace ThinMatmul.Aspect.Mesh.Emit
open Scale SmoothOrders ShortListScale IntegralPlain BudgetTransfer
open WordRAM.Flat WordRAM.Flat.Registers Cascade.Compile
open GroupedCopies (Target)
open IntegralList (ListForm merge Piece)
open GroupedRect.Combine (Block Batch)
variable {n I x y k C d : ℕ} {gs : SingleRun.Lists}
local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))

def rawLimit (f : ℕ) := 2304+6*f
def frameLimit (f : ℕ) := f+f*(f*f)

def meter (f : ℕ) :=
  let z := frameLimit f
  postPrice f (rawLimit f) (space z + z) + 100*(space z)^2 + (space z+1)^2

theorem polynomial : Poly meter := by
  have v := Poly.linear
  have a := (Poly.constant 2304).add ((Poly.constant 6).mul v)
  have z := v.add (v.mul (v.mul v))
  have l := space_poly z
  exact ((postPrice_poly v a (l.add z)).add ((Poly.constant 100).mul (l.power 2))).add
    ((l.add (Poly.constant 1)).power 2)

theorem resources_le (C n d : ℕ) : resources C n d ≤ fuel C n d :=
  Nat.le_mul_of_pos_right _ (by unfold expense;positivity)

theorem depth_le (C n d : ℕ) :
    resources C n d * expense d^5 ≤ fuel C n d :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
    (show 0<expense d by unfold expense;positivity) (by decide : 5≤20))

theorem raw_big (f : ℕ) : 2304 ≤ rawLimit f ∧ f ≤ rawLimit f := by unfold rawLimit;omega

theorem bound (hn : 513≤n) (hd : Φ n≤d) (brief : Brief n gs)
    (S : ∀ j, Source (Engine.allowed C n d) I x y k (Engine.moduli n gs j))
    (N : ∀ j, GroupedRect.Combine.Batch (S j).list 1 1)
    (w : Wiring (plain (Engine.moduli n gs) S N) (wiringCost n (rawLimit (fuel C n d))))
    (good : ∀ j, (S j).Good (N j))
    (hi : 0<I) (hx : 0<x) (hy : 0<y) (_hk : 0<k)
    (xy : I*(x*y) ≤ resources C n d) (yk : I*(y*k) ≤ resources C n d)
    (xk : I*(x*k) ≤ resources C n d) :
    (issue (Engine.moduli n gs) S N w).2 ≤ meter (fuel C n d) := by
  obtain ⟨spec,size,weight⟩ := Engine.orders hn brief
  obtain ⟨one,small⟩ := weight _ _ (fun j => (S j).power)
  have fit := fun j => And.intro (spec j).1 (size j)
  have ok := IntegralPlain.compile _ S fit _ one small
  have ord := Scale.room_cost hn hd
  have cap := resources_le C n d
  have u := JointTable.expense_fits C n d
  have many := ord.2.1.trans u
  have num : (indices n).length ≤ fuel C n d := by simpa [indices] using many
  let f := fuel C n d
  have low : f ≤ frameLimit f := Nat.le_add_right ..
  have extras := ok.extra.trans (Nat.mul_le_mul many (Nat.mul_le_mul cap (ord.2.2.1.trans u)))
  have ww := (Engine.emit_work hn hd brief S N good xy yk xk).2
  have a : I≤f := (Nat.le_mul_of_pos_right I (Nat.mul_pos hx hy)).trans (xy.trans cap)
  have z := (Nat.le_mul_of_pos_left _ hi).trans (xy.trans cap)
  have b : x≤f := (Nat.le_mul_of_pos_right x hy).trans z
  have c : y≤f := (Nat.le_mul_of_pos_left y hx).trans z
  have t : k≤f := (Nat.le_mul_of_pos_left k hy).trans
    ((Nat.le_mul_of_pos_left _ hi).trans (yk.trans cap))
  exact limit _ S N w num ok good fit small (ww.trans low) (hi.trans_le (a.trans low))
    (a.trans low) (b.trans low) (c.trans low) (t.trans low) (extras.trans (Nat.le_add_left ..))

/-- This width covers the address of any gate in the frozen lists as
well as the arrays of signed bits and the largest scalar before lowering. -/
def word (f : ℕ) := 32*(f+1)^2 + 2*space (frameLimit f) + 2

theorem word_poly : Poly word := by
  have v := Poly.linear
  have g := space_poly (v.add (v.mul (v.mul v)))
  exact (((Poly.constant 32).mul ((v.add (Poly.constant 1)).power 2)).add
    ((Poly.constant 2).mul g)).add (Poly.constant 2)

theorem bits (C : ℕ) (hn : 513 ≤ n) (hd : Φ n ≤ d) :
    n^29 + dim n ≤ word (fuel C n d) ∧
    decodeBits n (Engine.allowed C n d) ≤ word (fuel C n d) ∧
    2*space (frameLimit (fuel C n d))+1 ≤ word (fuel C n d) := by
  obtain ⟨_,_,di,nt,ell,cb⟩ := Scale.room_cost hn hd
  have u := JointTable.expense_fits C n d
  let f := fuel C n d
  have a : n^29 + dim n ≤ f+f := Nat.add_le_add (nt.trans u) (di.trans u)
  have b : bezoutBits n (Engine.allowed C n d) ≤ 28*f + 2*(f*f) :=
    Nat.add_le_add (Nat.mul_le_mul_left 28 (ell.trans u))
      (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (cb.trans u) u))
  have q : 28*f+2*(f*f) ≤ 32*(f+1)^2 := by rw [pow_two];nlinarith
  have e : f+f ≤ 28*f+2*(f*f) := by omega
  change n^29 + dim n ≤ word f ∧
    max (n^29 + dim n) (bezoutBits n (Engine.allowed C n d)) ≤ word f ∧
    2*space (frameLimit f)+1 ≤ word f
  unfold word
  omega

end ThinMatmul.Aspect.Mesh.Emit
