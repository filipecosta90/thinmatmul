import FullTransfer
import LowerArea

/-! Keep the polynomial clearing power through composition. The
integral list only needs a bound on its bit cost. Lemma F.2 asks
for a bound on the exponent itself. -/
set_option autoImplicit false
set_option maxRecDepth 5200
set_option maxHeartbeats 1900000
namespace ThinMatmul.BudgetTransfer.Packed
open ChainRows IntegralAlgebra IntegralLayers
open PackedFourier (Ticket trace)
open SingleRun (Three transforms)
open SmoothOrders (Reserved lengthAt maxBits needed commonBits paddedAt charge)
open Population (ell r)
open RunLoans (final)
open Initial (radius MatrixSlot)
noncomputable section
variable {μ n d L C M p m Q : ℕ} {plain : Bool} {a : Three n d μ}
  (b : Packed L a plain) {w : needed n a.lists → ℕ}
  (R : Reserved n (2^maxBits n) (lengthAt n a.lists) p m w)
  (reader : PackedBranch.Group.Reader (K R.1))

theorem chain_power (f : ℕ → ℕ)
    (order : let h := charge f
             ((transforms n a.lists).map h).sum + 2*d*(h (2^n)+h (2^(n+1))) ≤ 11620*(n*d))
    (hm : 1001 ≤ M) :
    (finish (bill (ChainRows.packing n d f (fun _ => stageLimit n M)) b.tickets + wiring)).power
      ≤ n^(M+2) := by
  let g := b.path.built
  have hn := g.hn
  have count : b.tickets.length * ell n ≤ 9*r n := by
    have eq : trace b.tickets = a.lists := g.agrees
    have e : b.tickets.length = a.lists.length := by rw [← eq,trace,List.length_map]
    rw [e]
    exact packing_length (by omega) a
  have bound := packing_work hn g.hu count hm
  have h := packing_bill n d M f (fun _ => stageLimit n M) b.tickets
    (fun _ _ => ⟨le_rfl,le_rfl,le_rfl⟩)
  let u := bill (ChainRows.packing n d f (fun _ => stageLimit n M)) b.tickets
  let c := bill (ColumnX.fee n d f) b.tickets
  have xp : u.power ≤ c.power + b.tickets.length*n^M := h.2.2
  have yp : c.power ≤ 120000*n*d*radius n := (ColumnX.bill_bound g f order).2.2
  change 0+(u.power+0+0) ≤ _
  have := Nat.mul_le_mul_left b.tickets.length (show n^M ≤ n^M+4 by omega)
  omega

theorem loaded_power {fee : Ticket → Limit} (ok : b.Ready R reader C (n^C) Q (bitCap n C) fee)
    (h : Paid n d C Q (finish (bill fee b.tickets + wiring))) :
    ∃ v : Loaders b R reader C, total v.X.fs v.Y.program v.Z.program ≤
      3*(finish (bill fee b.tickets + wiring)).power := by
  obtain ⟨i,j,run⟩ := b.run R reader ok
  let D := Prepared.startConfig L n b.roots
  let slots := Prepared.vectorSlots L n b.roots
  let nd := Prepared.vectorSlots_nd L n b.roots
  let g := b.path.built
  let f := b.body R reader
  let le := g.restored b.big
  obtain ⟨x,hx,dx,wt,bx,ex⟩ := b.left R reader (i:=i) (j:=j) run.x
  obtain ⟨y,sy,py,dy,ey,by'⟩ := ChainRows.vector (n:=n) (d:=d) (C:=C) (B:=bitCap n C)
    (a:=final L a 2) (b:=final L a 0) le slots nd h.wide (RootSteps.ys D)
    (RootSteps.pickY D) f.maps.right i.y j.y run.y
  obtain ⟨z,sz,pz,dz,ez,bz⟩ := ChainRows.vector (n:=n) (d:=d) (C:=C) (B:=bitCap n C)
    (a:=final L a 1) (b:=final L a 0) le slots nd h.wide (RootSteps.zs D)
    (RootSteps.pickZ D) f.maps.out i.z j.z run.z
  have size : slots.size = (b.formula R reader).terms :=
    (g.spare_vector_cost R b.paid b.path.matchJobs b.big reader).1
  have u : total x.fs y.program z.program ≤ 3*(finish (bill fee b.tickets + wiring)).power := by
    unfold total
    omega
  exact ⟨⟨x,hx,y,z,dx.trans h.depth,(Nat.mul_le_mul_right _ wt).trans h.grade,
    h.work (l:=y) (r:=z) (sy.trans size) (sz.trans size) py pz dy dz,bx,by',bz,u.trans h.power⟩,u⟩

theorem window_power (small : m ≤ 2^commonBits n)
    (order : let f := charge (paddedAt w)
             ((transforms n a.lists).map f).sum + 2*d*(f (2^n)+f (2^(n+1))) ≤ 11620*(n*d))
    (hm : 1001 ≤ M) (hc : 2*(36*M+120100)+8 ≤ C/2)
    (x : b.Windows R reader) (v : b.Companions R small reader M) :
    ∃ u : Loaders b R reader C, total u.X.fs u.Y.program u.Z.program ≤ 3*n^(M+2) := by
  have hn := b.path.built.hn
  have fan : n^210 ≤ n^C := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨u,pow⟩ := b.loaded_power R reader
    (b.ready_of_active_width R reader (by omega) fan (b.window_active R small reader hm x v))
    (b.chain_paid (paddedAt w) order (fun _ => stageLimit n M) hm hc
      (fun _ _ => ⟨le_rfl,le_rfl,le_rfl⟩))
  exact ⟨u,pow.trans (Nat.mul_le_mul_left _ (b.chain_power _ order hm))⟩

end
end ThinMatmul.BudgetTransfer.Packed

