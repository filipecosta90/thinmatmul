import ChainNearlyBill

/-! Restore the physical copies on all three legs, using a separate
polynomial upper bound for the first input's total grade budget. -/
namespace ThinMatmul.BudgetTransfer.Packed
open ChainRows IntegralAlgebra IntegralLayers Layer WindowPower
open Initial (matrixRows MatrixSlot)
open SmoothOrders (Reserved lengthAt maxBits needed commonBits paddedAt charge)
open PackedBranch (Group)
open PackedFourier (Ticket)
open SingleRun (Three transforms)
open ShortListScale (Φ)
open RunLoans (final)
open StoppedList (Input)
noncomputable section
variable {μ : ℕ} {plain : Bool}
variable {n d L M C Q p m : ℕ} {a : Three n d μ}
  (b : Packed L a plain) {w : needed n a.lists → ℕ}
  (R : Reserved n (2^maxBits n) (lengthAt n a.lists) p m w)
  (reader : Group.Reader (K R.1))

abbrev LooseLoad (C : ℕ) := Loaders b R reader C (n^(C/2))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1500000 in
theorem load_nearly {u t : Limit} {i : (b.arrays R.1).Placed (b.source R)}
    {j : (b.arrays R.1).Placed (finalTensor (L:=L) R)}
    (ok : (b.arrays R.1).Computes n d C (n^C) Q (bitCap n C) t i j (b.body R reader))
    (h : Paid n d C Q u) (depth : (finish t).steps = u.steps)
    (grade : (finish t).grade * Population.ell n ≤ n^(C/2)) (power : (finish t).power = u.power) :
    Nonempty (b.LooseLoad R reader C) := by
  let D := Prepared.startConfig L n b.roots
  let slots := Prepared.vectorSlots L n b.roots
  let nd := Prepared.vectorSlots_nd L n b.roots
  let g := b.path.built
  let f := b.body R reader
  let le := g.restored b.big
  obtain ⟨x,hx,dx,wt,bx,ex⟩ := b.left R reader (i:=i) (j:=j) ok.x
  obtain ⟨y,sy,py,dy,ey,by'⟩ := ChainRows.vector (n:=n) (d:=d) (C:=C) (B:=bitCap n C)
    (a:=final L a 2) (b:=final L a 0) le slots nd h.wide (RootSteps.ys D)
    (RootSteps.pickY D) f.maps.right i.y j.y ok.y
  obtain ⟨z,sz,pz,dz,ez,bz⟩ := ChainRows.vector (n:=n) (d:=d) (C:=C) (B:=bitCap n C)
    (a:=final L a 1) (b:=final L a 0) le slots nd h.wide (RootSteps.zs D)
    (RootSteps.pickZ D) f.maps.out i.z j.z ok.z
  have size : slots.size = (b.formula R reader).terms :=
    (g.spare_vector_cost R b.paid b.path.matchJobs b.big reader).1
  rw [depth] at dx dy dz
  rw [power] at ex ey ez
  refine ⟨⟨x,hx,y,z,dx.trans h.depth,(Nat.mul_le_mul_right _ wt).trans grade,
    h.work (l:=y) (r:=z) (sy.trans size) (sz.trans size) py pz dy dz,bx,by',bz,?_⟩⟩
  exact (Nat.add_le_add (Nat.add_le_add ex ey) ez).trans
    (le_trans (by rw [show 3*u.power = u.power+u.power+u.power by omega]) h.power)

set_option maxRecDepth 4500 in
set_option maxHeartbeats 1500000 in
theorem nearly_loaders
    (order : let f := charge (paddedAt w)
             ((transforms n a.lists).map f).sum + 2*d*(f (2^n)+f (2^(n+1))) ≤ 11620*(n*d))
    (hm : 1001 ≤ M) (hc : 2*(36*M+120100)+8 ≤ C/2)
    (ok : b.Ready R reader 7 (Initial.width n) (2^(M*d)) (n^29)
      (ChainRows.packing n d (paddedAt w) (fun _ => loose n M)) true) :
    Nonempty (b.LooseLoad R reader C) := by
  obtain ⟨i,j,run⟩ := b.run R reader ok
  obtain ⟨paid,steps,grade,power⟩ := b.nearly_paid (paddedAt w) order hm hc
  have hn := b.path.built.hn
  have fan := (Initial.width_bound hn).trans
    (Nat.pow_le_pow_right (by omega : 0 < n) (show 31 ≤ C by omega))
  exact b.load_nearly R reader (i:=i) (j:=j)
    (run.raise (by omega) (by omega) fan le_rfl (height hn (by omega)))
    paid steps grade power

end
end ThinMatmul.BudgetTransfer.Packed
