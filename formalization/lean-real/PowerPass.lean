import PowerActual
import StraightSourceDebitProject
import PowerDebit
import PowerTransfer
import GuardedPageRun

/-! Uniformity of the combined charges for all candidate powers, all
three station depths, all seed moduli, and all explored branches. -/
namespace ThinMatmul.Cascade.Compile.Guarded
open BudgetTransfer ShortListScale
variable {n i j C L N D : ℕ}

def Allows (L C D : ℕ) := ∀ n : ℕ, 0 < n → Degree n L (catalogCost L C) (D*n)

/-- Account for the unprojected source before counting the projected
program. Billing every admissible panel shape covers early exits. -/
def singleFee (h : Allows L C D) (N : ℕ) (p : Station n C L) (q u v : ℕ) :=
  p.debit q +
    if f : Φ n ≤ q ∧ q ≤ u*v ∧ cheap n N q ∧ u ≤ N ∧ v ≤ N then
      let b := Flat.flatten p.cat
      let ok := Flat.flatten_valid p.cat
      let power := h n (by have := p.cat.large;omega)
      let names := Flat.scanReceipt p.cat f.1 power (cheap_iff.mp f.2.2.1) f.2.2.2.1 f.2.2.2.2 f.2.1
      b.sourceCount ok f.1 f.2.1 + b.projectCharge ok f.1 f.2.1 + names.val
    else 0

noncomputable def maxFee (C D N : ℕ) :=
  Flat.ceiling C D N + (Flat.projectCap C D N + Flat.scanBound C D N)

def charges (e : Allows L C D) (N : ℕ) (a : Station n C L) (b : Station i C L) (c : Station j C L) : List Entry → ℕ
  | (q,u,v,_,_)::(r,h,w,_,_)::(t,x,y,_,_)::_ =>
    singleFee e N a q u v + singleFee e N b r h w + singleFee e N c t x y
  | _ => 0

def computations (M : Machine) (e : Allows M.L M.J D) (N : ℕ) :=
  (M.table.stations.map fun p =>
    ((trials [M.n,M.mid,M.bot] N).map (charges e (8*N) p.1 p.2.1 p.2.2)).sum).sum

theorem one_power (p : Station n C L) {q u v : ℕ} (room : 2^(n*q) ≤ N) (hu : u ≤ N) (hv : v ≤ N)
    (h : ∀ n : ℕ, 0 < n → Degree n L (catalogCost L C) (D*n)) :
    singleFee (D:=D) h N p q u v ≤ maxFee C D N := by
  have deg := h n (by have := p.cat.large;omega)
  unfold singleFee
  refine Nat.add_le_add (Flat.Book.uniform_debit _ (Flat.flatten_valid p.cat) room deg) ?_
  split
  · next fit =>
    exact Nat.add_le_add (Flat.Book.charged _ (Flat.flatten_valid p.cat) fit.1 deg room hu hv fit.2.1)
      (Flat.scanReceipt p.cat fit.1 deg room hu hv fit.2.1).property
  exact Nat.zero_le _

noncomputable def threeFees (C D N : ℕ) := maxFee C D N + maxFee C D N + maxFee C D N

theorem per_record (a : Station n C L) (b : Station i C L) (c : Station j C L)
    {xs : List Entry} (hit : xs ∈ trials [n,i,j] N)
    (h : ∀ n : ℕ, 0 < n → Degree n L (catalogCost L C) (D*n)) :
    charges (D:=D) h (8*N) a b c xs ≤ threeFees C D (8*N) := by
  obtain ⟨q,_,_,_,_,xs,rfl,x,xu,xv,_,_,hit,amp⟩ := unroll hit (N:=8*N) le_rfl
  obtain ⟨r,_,_,_,_,xs,rfl,y,yu,yv,_,_,hit,amp⟩ := unroll hit amp
  obtain ⟨t,_,_,_,_,_,rfl,z,zu,zv,_,_,_,_⟩ := unroll hit amp
  exact Nat.add_le_add (Nat.add_le_add (one_power a x xu xv h) (one_power b y yu yv h)) (one_power c z zu zv h)

theorem full_computations (C L D : ℕ) :
    ∃ k : ℕ, ∀ M : Machine, M.L = L → M.J = C → ∀ h : Allows M.L M.J D, ∀ N, Fits M N →
      computations M h N ≤ (N+2)^k := by
  obtain ⟨s,cost⟩ := (Flat.ceiling_poly C D).add ((Flat.projectCap_poly C D).add (Flat.scan_poly C D))
  have e := (Poly.constant 8).mul Poly.linear
  have f := e.add (Poly.constant 1)
  have x : Poly (fun N => maxFee C D (8*N)) := by
    obtain ⟨r,b⟩ := (e.add (Poly.constant 2)).power s
    exact ⟨r,fun N => (cost (8*N)).trans (b N)⟩
  obtain ⟨k,p⟩ := (f.mul (f.mul f)).mul ((f.power 15).mul ((x.add x).add x))
  refine ⟨k,?_⟩
  intro M l j h N fit
  subst L C
  have len := M.count.trans (Nat.mul_le_mul (Nat.succ_le_succ fit.1)
    (Nat.mul_le_mul (Nat.succ_le_succ fit.2.1) (Nat.succ_le_succ fit.2.2)))
  rw [← Meter.stations,List.length_map] at len
  refine le_trans ?_ (p N)
  refine le_trans ?_ (Nat.mul_le_mul_right _ len)
  apply sum_bounded
  intro tr _
  refine le_trans ?_ (Nat.mul_le_mul_right _ (trials_bound [M.n,M.mid,M.bot] N))
  exact sum_bounded _ _ (fun _ hit => per_record tr.1 tr.2.1 tr.2.2 hit h)

end ThinMatmul.Cascade.Compile.Guarded
