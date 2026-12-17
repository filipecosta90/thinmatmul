import PlaceWirePoolFlow

/-! Run the return algorithm on an actual group. Each leg recomputes
the initial loan and denominator so that no memoization hypothesis is
needed. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 6800
namespace ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost.Pool
open PackedBranch (Job Shapes batches)
open PackedFourier (Ticket Chain loan trace)
open BudgetTransfer (Packed)
open SingleRun (Three)
open Cascade.Compile (Poly)
open Population (ell r)
variable {n d L μ s : ℕ} {plain : Bool} {T : Three n d μ} {t : Ticket}
  {F G : Shapes s} {ts : List Ticket}

theorem root_count (c : Chain s n ts F G) (h : t ∈ ts) : t.size ≤ s := by
  induction c with
  | done => cases h
  | step π _ _ _ ih =>
    rcases List.mem_cons.mp h with rfl|a
    · exact roots_le π
    exact ih a

def loanLimit (n : ℕ) := 29*(n*(n+1)^3)*(2*n^5)
def rangeLimit (n : ℕ) :=
  n^2+n^2*n^100+n^100 + (loanLimit n + n^50*(2*n)+n^2*n^100) +
    (n+n*50) + (2+2*loanLimit n)

def runLeg (n : ℕ) (t : Ticket) (i : Fin 3) : Invoice ℕ :=
  let A := SingleRun.loan 29 n*t.size
  let x := power 2 A
  let h := power n 50
  let z := travel i h.value t.blocks x.value
  ⟨z.value,z.bits+x.bits+h.bits+64*(n+t.size+A+64)^3⟩

theorem runLeg_eq (n : ℕ) (t : Ticket) (i : Fin 3) :
    (runLeg n t i).value = tailDots n t.size t.blocks i := by
  have e : 2^(SingleRun.loan 29 n*t.size) = loan t.size n i :=
    (SingleRun.loan_eq t.size n i).symm
  simp only [runLeg,power_eq,e,travel_eq,tailDots]

def perLeg (n : ℕ) :=
  let W := rangeLimit n
  4+(2*n^100+5*n^6+2*n)*cost W + (4+loanLimit n*unitPrice W) +
    (4+50*unitPrice W) + 64*(n+2*n^5+loanLimit n+64)^3

theorem runLeg_le (b : Packed L T plain) (seen : t ∈ b.tickets) (i : Fin 3) :
    (runLeg n t i).bits ≤ perLeg n := by
  have hn := b.path.built.hn
  have z : 257 ≤ n := by omega
  have e := (Population.mesh_size z).2.1
  have u : t.size ≤ 2*n^5 :=
    (root_count b.path.built.path seen).trans (Nat.mul_le_mul_left 2 b.path.built.hu)
  have nb : t.blocks.length ≤ 2*n := by
    have s := b.path.matchJobs.short seen
    exact ((Nat.le_mul_of_pos_right _ (Population.ell_pos n)).trans s).trans
      (Nat.mul_le_mul_left _ e)
  have hl := b.belongs (batches t.blocks) (List.mem_map_of_mem
      (f:=fun j : Ticket => batches j.blocks) seen)
  have j := length_bound b hl
  have hs : mass (batches t.blocks) ≤ n^100 := (Nat.le_add_left ..).trans (b.batch_sum hl)
  have ok : Ready (n^2) t.blocks :=
    fun l h g hg => (b.path.sizes t seen l h g hg).2
  have m : ell n ≤ n+1 := by
    rw [ell];have := Nat.log2_le_self (n-1);omega
  have a : SingleRun.loan 29 n*t.size ≤ loanLimit n := by
    unfold loanLimit SingleRun.loan;gcongr
  have cap : SingleRun.loan 29 n*t.size + n^50*t.blocks.length + n^2*mass (batches t.blocks)
      ≤ loanLimit n + n^50*(2*n)+n^2*n^100 := by gcongr
  let W := rangeLimit n
  have big : n^2+n^2*n^100+n^100 ≤ W := by unfold W rangeLimit;omega
  have room := cap.trans (show loanLimit n + n^50*(2*n)+n^2*n^100 ≤ W by
    unfold W rangeLimit;omega)
  have v := travel_cost i ok hs (le_refl (2^(SingleRun.loan 29 n*t.size))) big room
  have x := power_cost (le_refl 2) a (show 2+2*loanLimit n ≤ W by unfold W rangeLimit;omega)
  have y := power_cost (le_refl n) (le_refl 50) (show n+n*50 ≤ W by unfold W rangeLimit;omega)
  simp only [runLeg,power_eq,perLeg]
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (v.trans ?_) (x.trans ?_)) y) ?_
  all_goals gcongr

def ticketCharge (n : ℕ) (t : Ticket) :=
  (runLeg n t 0).bits+(runLeg n t 1).bits+(runLeg n t 2).bits

theorem ticketCharge_le (b : Packed L T plain) (seen : t ∈ b.tickets) :
    ticketCharge n t ≤ 3*perLeg n := by
  have h := runLeg_le b seen
  exact (Nat.add_le_add (Nat.add_le_add (h 0) (h 1)) (h 2)).trans_eq (by omega)

def totalCharge (b : Packed L T plain) := (b.tickets.map (ticketCharge n)).sum

def pathPrice (n : ℕ) := 9*n*(3*perLeg n)

theorem totalCharge_le (b : Packed L T plain) : totalCharge b ≤ pathPrice n := by
  have hn : 257 ≤ n := by have := b.path.built.hn;omega
  have eq : trace b.tickets = T.lists := b.path.built.agrees
  have len : b.tickets.length = T.lists.length := by rw [← eq,trace,List.length_map]
  have size : b.tickets.length ≤ 9*n := by
    rw [len]
    exact (Nat.le_mul_of_pos_right _ (Population.ell_pos n)).trans
      ((packing_length hn T).trans (Nat.mul_le_mul_left _ (Population.mesh_size hn).2.1))
  have add (l : List Ticket) (sub : ∀ j ∈ l, j ∈ b.tickets) :
      (l.map (ticketCharge n)).sum ≤ l.length*(3*perLeg n) := by
    induction l with
    | nil => simp
    | cons z zs ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul zs.length,
        Nat.add_comm (zs.length * _)]
      exact Nat.add_le_add (ticketCharge_le b (sub z List.mem_cons_self))
        (ih (fun i h => sub i (List.mem_cons_of_mem _ h)))
  exact (add _ (fun _ x => x)).trans (Nat.mul_le_mul_right _ size)

end ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost.Pool
