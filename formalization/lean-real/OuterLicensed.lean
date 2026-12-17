import OuterApply
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4800
set_option cleanup.letToHave false
namespace ThinMatmul.ChainRows.Prefix.Outer
open IntegralAlgebra
open IntegralAlgebra.VectorBranch (On Fixed Selected)
open IntegralAlgebra.Initial.Replay.GradeMeter (Bill)
open PackedHistory (History Batch)
open PackedBranch (Job batches)
open HistoryCost
open SingleRun (ranks)
open Cascade.Compile (Poly)
variable {A X Y Z U S : Type} {N B H I d m r n t R K w v : ℕ}
  {xs : List X} {ys : List Y} {l : List Batch} {bs : List (List Job)}
open PackedBranch (Group Shapes Dots Fits config trimX)
open PackedBranch.Parallel (Flow)
variable {F G : Shapes t} {V : Dots}

open IntegralAlgebra.Initial.Replay.GradeMeter (ChartSlot)
open IntegralAlgebra.Initial (reserve)
open PackedFourier (loan Chain Ticket trace)
open LiveCap.Inventory (logPath ledger)
open ColumnX (grid padded)
open SingleRun (Three radix columns)
open BudgetTransfer (Packed)
open PackedRestriction (tags)
open MultiState (schedule Shape)
variable {L u μ : ℕ} {plain : Bool} {a : Three n d μ}

open BudgetTransfer.Flat (rowTotal)
variable {hn : 513 ≤ n} {z : Adaptive} {ts : List Ticket}

/-- Process the exact groups in chain order, consuming a disjoint
contiguous segment of the price list for each group. No membership
or deduplication is used to consume these charges. -/
def Journey [DecidableEq S] (hm : 0<m) (d : ℕ) (s : Schedule S)
    (nd : s.entries.Nodup) :
    {ts : List Ticket} → {F G : Shapes t} → Chain t n ts F G → List ℕ → Prop
 | _,_,_,.done,pay => pay = []
 | _,_,_,@Chain.step _ _ _ _ bs _ _ _ _ _ _ g tail,pay =>
     ∃ x y : List ℕ, pay = x ++ y ∧ x.length = bs.length ∧
       Funded hm n d s nd g x ∧ Journey hm d s nd tail y

theorem journey [DecidableEq S] (hm : 0<m) (hn : 513 ≤ n) (b : Packed L a plain)
    (s : Schedule S) (nd : s.entries.Nodup) (z : Adaptive)
    (c : Chain t n ts F G) (sub : trace ts ⊆ a.lists)
    (seen : ∀ {k bs U W} (g : Group k (n^50) bs (loan k n) U W),
        Occurs g c → Occurs g b.path.built.path) :
    Journey hm d s nd c ((logPath hm hn z c).map (fun _ => boardPrice n s.size)) := by
  induction c with
  | done => rfl
  | @step j k bs P Q ts R π E g tail ih =>
    rw [Journey,logPath,List.map_append]
    refine ⟨_,_,rfl,?_,funded hm hn b s nd z (seen g (.head π E tail)) ?_,ih ?_ ?_⟩
    · rw [List.length_map,(LiveCap.Inventory.ledger_sizes hm hn z g).1]
    · exact sub List.mem_cons_self
    · intro l hl
      exact sub (List.mem_cons_of_mem _ hl)
    · intro _ _ _ _ j hit
      exact seen j (.next π E g tail hit)

theorem licensed (hm : 0<m) (b : Packed L (Adaptive.traces hn d z) plain) :
    ∃ pay : List ℕ, pay.sum = rowTotal hm b ∧
      ∃ nd : (BudgetTransfer.Flat.Ports.inputs b).slots.entries.Nodup,
        Journey hm d (BudgetTransfer.Flat.Ports.inputs b).slots nd b.path.built.path pay := by
  have nd : (BudgetTransfer.Flat.Ports.inputs b).slots.entries.Nodup := (BudgetTransfer.Flat.Ports.inputs b).distinct
  exact ⟨_,rfl,nd,journey hm hn b _ nd z b.path.built.path
    (by rw [b.path.built.agrees]) (fun _ h => h)⟩
end ThinMatmul.ChainRows.Prefix.Outer
