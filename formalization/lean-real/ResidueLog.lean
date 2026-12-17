import WindowRecordFile
import WindowSelectBound
import SeedToll
import TowerAll

/-! Export the local signed pages in the same order as the recorded
route. Membership holds in both directions and the length
counts repeated blocks with multiplicity. -/
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000
set_option autoImplicit false
namespace ThinMatmul.IntegralAlgebra.Recover.Radix
open PackedBranch (Job Shapes Dots Group Plan Pooled Pools returned)
open PackedFourier (Chain Ticket loan)
open ChainRows (Occurs)
open LiveCap
open LiveCap.Computed.Storage (returned_compiled)
open LiveCap.Inventory (logPath log_sizes ledger_sizes)
open Bits
open BudgetTransfer (Packed)
variable {m n d s k N L : ℕ} {hm : 0 < m} {jobs : List Job} {F G : Shapes s}
    {V W : Dots} {q : Plan s jobs F G} {z : Adaptive} {x : Pools} {A B : Shapes k}
    {bs : List (List Job)} {ts : List Ticket} {v : Option (Word × ℕ)}

attribute [local csimp] returned_compiled
variable (hm : 0 < m) (hn : 513 ≤ n) (z : Adaptive) (N : ℕ)

def emitOne (q : Plan s jobs F G) {x : Pools} (ok : Pooled jobs (n^50) V x) :=
  let price := (LiveCap.Inventory.Meter.choose hm hn z q V (n^50)).2
  (write hm hn z q (Nat.pow_pos (by omega)) ok N).map fun c => (c.1,price + c.2)

def readerLimit (N : ℕ) := LiveCap.Inventory.Meter.priceCap N + fileLimit N

theorem readerLimit_poly : Cascade.Compile.Poly readerLimit :=
  LiveCap.Inventory.Meter.priceCap_poly.add fileLimit_poly

def emitGroup : {bs : List (List Job)} → {V : Dots} → {F G : Shapes s} →
    Group s (n^50) bs V F G → List (Option (Word × ℕ))
  | _,_,_,_,.done => []
  | _,_,_,_,.step q _ ok tail => emitOne hm hn z N q ok :: emitGroup tail

def emitPath : {ts : List Ticket} → {F G : Shapes s} → Chain s n ts F G → List (Option (Word × ℕ))
  | _,_,_,.done => []
  | _,_,_,.step _ _ g tail => emitGroup hm hn z N g ++ emitPath tail

theorem path_length (p : Chain s n ts F G) :
    (emitPath hm hn z N p).length = (logPath hm hn z p).length := by
  have aux {s : ℕ} {bs : List (List Job)} {V} {F G : Shapes s}
      (g : Group s (n^50) bs V F G) :
      (emitGroup hm hn z N g).length = (LiveCap.Inventory.ledger hm hn z g).length := by
    induction g with
    | done => rfl
    | step _ _ _ _ ih => exact congrArg Nat.succ ih
  induction p with
  | done => rfl
  | step _ _ g _ ih => rw [emitPath,logPath,List.length_append,List.length_append,aux,ih]

theorem group_iff (g : Group s (n^50) bs V F G) :
    v ∈ emitGroup hm hn z N g ↔
    ∃ (jobs : List Job) (U W : Shapes s) (D : Dots) (x : Pools) (q : Plan s jobs U W)
      (ok : Pooled jobs (n^50) D x) (before after : List (List Job)),
      AtBlock q ok g before after ∧ v = emitOne hm hn z N q ok := by
  constructor
  · induction g with
    | done => intro h; contradiction
    | step p x fit r ih =>
      intro h
      rcases List.mem_cons.mp h with rfl|mem
      · exact ⟨_,_,_,_,_,p,fit,_,_,.head _,rfl⟩
      obtain ⟨_,_,_,_,_,q,ok,_,_,hit,e⟩ := ih mem
      exact ⟨_,_,_,_,_,q,ok,_,_,.next p x fit r hit,e⟩
  · rintro ⟨_,_,_,_,_,q,ok,_,_,hit,rfl⟩
    induction hit with
    | head => exact List.mem_cons_self
    | next _ _ _ _ _ ih => exact List.mem_cons_of_mem _ ih

theorem path_iff (p : Chain s n ts F G) :
    v ∈ emitPath hm hn z N p ↔ ∃ (k : ℕ) (bs : List (List Job)) (U W : Shapes k)
      (g : Group k (n^50) bs (loan k n) U W), Occurs g p ∧ v ∈ emitGroup hm hn z N g := by
  constructor
  · induction p with
    | done => intro h; contradiction
    | step π e g tail ih =>
      intro h
      rcases List.mem_append.mp h with hg|ht
      · exact ⟨_,_,_,_,g,.head π e tail,hg⟩
      obtain ⟨_,_,_,_,g',seen,w⟩ := ih ht
      exact ⟨_,_,_,_,g',.next π e g tail seen,w⟩
  · rintro ⟨_,_,_,_,_,seen,w⟩
    induction seen with
    | head => exact List.mem_append.mpr (.inl w)
    | next _ _ _ _ _ ih => exact List.mem_append.mpr (.inr ih)


end ThinMatmul.IntegralAlgebra.Recover.Radix
