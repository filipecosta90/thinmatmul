import ChainBillCore
import ChainEnd
import ChainStageActual

/-! Compile the budget of the packed chain from the stage budgets
and the actual multiset of padded Fourier orders. -/
namespace ThinMatmul.ChainRows
open IntegralAlgebra
open IntegralAlgebra.Initial (radius)
open PackedFourier (Ticket trace)
open PackedBranch (batches)
open Population (ell r)
open SingleRun (Three columns radix integers)
open BudgetTransfer (bitCap)
open ShortListScale (Φ)
noncomputable section
variable {n d M C : ℕ}

def packing (n d : ℕ) (p : ℕ → ℕ) (stage : Ticket → Limit) (t : Ticket) :=
  wiring + wiring + (wiring + (columnCost n d p (batches t.blocks) + stage t)) + wiring

theorem packing_bill (n d M : ℕ) (p : ℕ → ℕ) (stage : Ticket → Limit) (ts : List Ticket)
    (s : ∀ t ∈ ts, (stage t).steps ≤ n^M ∧ (stage t).grade ≤ M*r n ∧ (stage t).power ≤ n^M) :
    let z := bill (packing n d p stage) ts
    let c := bill (ColumnX.fee n d p) ts
    z.steps ≤ c.steps + integers n (trace ts) + ts.length*(n^M+4) ∧
    z.grade ≤ c.grade + ts.length*(M*r n+4) ∧
    z.power ≤ c.power + ts.length*n^M := by
  induction ts with
  | nil => simp [bill,wiring,trace,integers]
  | cons t ts ih =>
    obtain ⟨hs,hg,hp⟩ := s t List.mem_cons_self
    let z := bill (packing n d p stage) ts
    let c := bill (ColumnX.fee n d p) ts
    let u := ColumnX.fee n d p t
    let j := 3*columns (radix n) (batches t.blocks)
    obtain ⟨is,ig,ip⟩ := ih (fun u hu => s u (List.mem_cons_of_mem t hu))
    change z.steps ≤ c.steps + integers n (trace ts) + ts.length*(n^M+4) at is
    change z.grade ≤ c.grade + ts.length*(M*r n+4) at ig
    change z.power ≤ c.power + ts.length*n^M at ip
    change 1+1+(1+(u.steps+j+(stage t).steps))+1+z.steps ≤
      u.steps+c.steps+(j+integers n (trace ts)) + (ts.length+1)*(n^M+4) ∧
      1+1+(1+(u.grade+0+(stage t).grade))+1+z.grade ≤
        u.grade+c.grade+(ts.length+1)*(M*r n+4) ∧
      0+0+(0+(u.power+0+(stage t).power))+0+z.power ≤
        u.power+c.power+(ts.length+1)*n^M
    simp only [Nat.succ_mul]
    omega

end
end ThinMatmul.ChainRows

namespace ThinMatmul.BudgetTransfer.Packed
open ChainRows IntegralAlgebra
open Initial (radius)
open PackedFourier (Ticket trace)
open SingleRun (Three integers transforms)
open Population (ell r)
noncomputable section
variable {μ : ℕ} {plain : Bool}
variable {n d M C L : ℕ} {a : Three n d μ}

theorem chain_paid (b : Packed L a plain) (f : ℕ → ℕ)
    (order : let h := SmoothOrders.charge f
             ((transforms n a.lists).map h).sum + 2*d*(h (2^n)+h (2^(n+1))) ≤ 11620*(n*d))
    (stage : Ticket → Limit) (hm : 1001 ≤ M) (hc : 2*(36*M+120100)+8 ≤ C/2)
    (s : ∀ t ∈ b.tickets, (stage t).steps ≤ n^M ∧ (stage t).grade ≤ M*r n ∧ (stage t).power ≤ n^M) :
    Paid n d C (2^(M*d)) (finish (bill (ChainRows.packing n d f stage) b.tickets + wiring)) := by
  let b₀ := b.path.built
  have hn := b₀.hn
  have mesh := Population.mesh_size (show 257 ≤ n by omega)
  have hd : n ≤ d := (Nat.le_mul_of_pos_right _ mesh.1).trans
    ((Nat.le_mul_of_pos_right _ (Population.ell_pos n)).trans b₀.hd)
  have h := packing_bill n d M f stage b.tickets s
  dsimp only at h
  have eq : trace b.tickets = a.lists := b₀.agrees
  rw [eq] at h
  have len : b.tickets.length * ell n ≤ 9*r n := by
    have e : b.tickets.length = a.lists.length := by rw [← eq,trace,List.length_map]
    rw [e]
    exact packing_length (by omega) a
  obtain ⟨xs,xg,xp⟩ := h
  obtain ⟨ys,yg,yp⟩ := ColumnX.bill_bound b₀ f order
  let u := bill (ChainRows.packing n d f stage) b.tickets
  let c := bill (ColumnX.fee n d f) b.tickets
  change u.steps ≤ c.steps + integers n a.lists + b.tickets.length*(n^M+4) at xs
  change u.grade ≤ c.grade + b.tickets.length*(M*r n+4) at xg
  change u.power ≤ c.power + b.tickets.length*n^M at xp
  change c.steps ≤ 120000*n*d at ys
  change c.grade * ell n ≤ 120000*n at yg
  change c.power ≤ 120000*n*d*radius n at yp
  have hi := ColumnX.narrow b₀
  have bound := packing_work hn b₀.hu len hm
  have z : 120000*n*d ≤ 120000*n*d*radius n := Nat.le_mul_of_pos_right _
    (Nat.two_pow_pos _)
  apply packing_allowance hn hd hm hc
  · change 1+(u.steps+1+1) ≤ _
    omega
  · change (1+(u.grade+1+1))*ell n ≤ _
    have h : 1+(u.grade+1+1) ≤ c.grade + (b.tickets.length*(M*r n+4)+3) := by omega
    refine (Nat.mul_le_mul_right _ h).trans ?_
    rw [Nat.add_mul]
    exact (Nat.add_le_add_right yg _).trans (packing_grade hn len M)
  · change 0+(u.power+0+0) ≤ _
    have := Nat.mul_le_mul_left b.tickets.length (show n^M ≤ n^M+4 by omega)
    omega

end
end ThinMatmul.BudgetTransfer.Packed
