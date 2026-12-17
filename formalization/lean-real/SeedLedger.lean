import SeedInvoice

/-! Replay tapes in the same order as the realized chain, including the
rank branches of each constituent group. -/
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000
set_option autoImplicit false
namespace ThinMatmul.LiveCap.Inventory
open PackedBranch (Job Shapes Dots Group Plan Pooled Pools returned)
open PackedFourier (Chain Ticket loan)
open ChainRows (Occurs)
open Computed.Storage (chainSlots groupSlots returned_compiled)
open BudgetTransfer (Packed)
variable {m n d s k N L : ℕ} {hm : 0 < m} {jobs : List Job} {F G : Shapes s}
    {V W : Dots} {q : Plan s jobs F G} {z : Adaptive} {x : Pools} {A B : Shapes k}
    {bs : List (List Job)} {ts : List Ticket} {v : Slip}

attribute [local csimp] returned_compiled
variable (hm : 0 < m) (hn : 513 ≤ n) (z : Adaptive)

def ledger : {bs : List (List Job)} → {V : Dots} → {F G : Shapes s} →
    Group s (n^50) bs V F G → List Slip
  | _,_,_,_,.done => []
  | _,_,_,_,.step q _ ok tail => ticket hm hn z q ok :: ledger tail

def logPath : {ts : List Ticket} → {F G : Shapes s} → Chain s n ts F G → List Slip
  | _,_,_,.done => []
  | _,_,_,.step _ _ g tail => ledger hm hn z g ++ logPath tail

theorem ledger_sizes (g : Group s (n^50) bs V F G) :
    (ledger hm hn z g).length = bs.length ∧
      ((ledger hm hn z g).map Slip.words).sum = groupSlots g := by
  induction g with
  | done => exact ⟨rfl,rfl⟩
  | step q _ ok tail ih =>
    simp only [ledger,List.length_cons,List.map_cons,List.sum_cons,ih.1,ih.2,groupSlots]
    exact ⟨trivial,rfl⟩

theorem log_sizes (p : Chain s n ts F G) :
    (logPath hm hn z p).length = (ts.map fun t => t.blocks.length).sum ∧
      ((logPath hm hn z p).map Slip.words).sum = chainSlots p := by
  induction p with
  | done => exact ⟨rfl,rfl⟩
  | step π e g tail ih =>
    obtain ⟨x,y⟩ := ledger_sizes hm hn z g
    simp only [logPath,List.length_append,List.map_cons,List.map_append,List.sum_append,
      List.sum_cons,x,y,ih.1,ih.2,chainSlots,and_self]

theorem ledger_iff (g : Group s (n^50) bs V F G) :
    v ∈ ledger hm hn z g ↔
    ∃ (jobs : List Job) (U W : Shapes s) (D : Dots) (x : Pools) (q : Plan s jobs U W)
      (ok : Pooled jobs (n^50) D x) (before after : List (List Job)),
      AtBlock q ok g before after ∧ v = ticket hm hn z q ok := by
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

theorem log_iff (p : Chain s n ts F G) :
    v ∈ logPath hm hn z p ↔ ∃ (k : ℕ) (bs : List (List Job)) (U W : Shapes k)
      (g : Group k (n^50) bs (loan k n) U W), Occurs g p ∧ v ∈ ledger hm hn z g := by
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

variable {z hn} {plain : Bool}

theorem log_bound (b : Packed L (Adaptive.traces hn d z) plain)
    (good : Timed z b.path.built.path) (room : 2^(n*d) ≤ N)
    (hit : v ∈ logPath hm hn z b.path.built.path) :
    v.fee ≤ blockLimit N ∧ v.code.isSome := by
  obtain ⟨_,_,_,_,g,seen,here⟩ := (log_iff hm hn z _).mp hit
  obtain ⟨_,_,_,_,_,q,ok,_,_,mem,rfl⟩ := (ledger_iff hm hn z g).mp here
  obtain ⟨u,_,_,mark⟩ := timed_site b good seen mem
  obtain ⟨debit,_,_,_,_,has,_⟩ := ticket_exact hm u mark ok room
  exact ⟨debit,has⟩

end ThinMatmul.LiveCap.Inventory
