import OuterMeter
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


/-- A witness prices every table on every crop on a fixed physical
schedule. The table order is the schedule order supplied by the
calling chart, not a choice by the allocator. -/
def Admits (n d : ℕ) (s : Schedule S) (p : Cells (padded n d) A xs ↪ S) (price : ℕ) :=
  ∃ code : Built p (limit n s.size),
    ∀ (r : ℕ) (hr : r ≤ reserve n d) (rs : Schedule (ChartSlot n d r A xs)),
    rs.entries.Nodup →
      rs.entries.map (fun x => (getRow code hr x).out) =
        rs.entries.map ((Machine.Space.fit hr).trans p) ∧
      rs.total (fun x => margin n s.size * (getRow code hr x).fee) ≤ price

def Admitted (hm : 0<m) (pos : 0<w) (I n d : ℕ) (s : Schedule S) :
    {bs : List (List Job)} → {V : Dots} → {F G : Shapes t} →
    Group t w bs V F G → {A : Type} → (A → History (batches bs)) →
    (Cells (padded n d) A (Flow.rows I V F) ↪ S) → List ℕ → Prop
 | _,_,_,_,.done,_,_,_,bills => bills = []
 | _,V,F,_,@Group.step _ _ l bs _ _ _ _ q _ ok tail,_,p,src,bills =>
   let hd := first (l:=l.map Job.batch) (r:=batches bs) p
   let tl := last (l:=l.map Job.batch) (r:=batches bs) p
   let room := block_room hm q I pos ok
   bills ≠ [] ∧
   (∀ U : Dots, ∀ fit : Fits U V,
     Admits n d s ((includeCells (trimX (IntegralAlgebra.K hm) I F fit)).trans src)
       (bills.headD 0)) ∧
     Admitted hm pos I n d s tail tl (liftRooms room hd src) bills.tail

private theorem general (s : Schedule S) (L P : ℕ)
    (adv : ∀ {A X : Type} {xs : List X} (p : Cells (padded n d) A xs ↪ S),
      Built p L → Admits n d s p P)
    (hm : 0<m) (hn : 513 ≤ n) (pos : 0<n^50) (I : ℕ)
    (z : Adaptive) (g : Group t (n^50) bs V F G)
    (p : A → History (batches bs)) (src : Cells (padded n d) A (Flow.rows I V F) ↪ S)
    (files : Files hm pos I (padded n d) L g p src) :
    Admitted hm pos I n d s g p src
      ((ledger hm hn z g).map (fun _ => P)) := by
  induction g generalizing A with
  | done => rfl
  | step q x ok tail ih =>
    rw [Files] at files
    rw [Admitted,ledger,List.map_cons]
    simp only [List.headD_cons,List.tail_cons]
    exact ⟨List.cons_ne_nil _ _,fun U fit =>
      adv _ (files.1 U fit),ih _ _ files.2⟩

variable {g : Group t (n^50) bs (loan t n) F G}
def Funded [DecidableEq S] (hm : 0<m) (n d : ℕ) (s : Schedule S)
    (nd : s.entries.Nodup) (g : Group t (n^50) bs (loan t n) F G) (bills : List ℕ) :=
  ∀ (I u : ℕ) (_ : 0 < SingleRun.issued n I (batches bs)) (pos : 0 < n^50)
    (room : padded n d*u*(Flow.rows I (loan t n) F).length ≤ s.size)
    (p : School n u (batches bs) → History (batches bs)),
    let l := batches bs
    letI : DecidableEq (On (Flow.rows I (loan t n) F)) :=
      inferInstanceAs (DecidableEq (On (schedule I (loan t n 2) (loan t n 1) (Shape.x ∘ F))))
    let addr : Ports (padded n d*u) (Flow.rows I (loan t n) F) S :=
      serial ((Schedule.fin _).pair (keys _)) s ⟨place _ s nd room⟩
    let mid := subarray (R:=grid n l) (d:=columns (radix n) l) (tags (radix n) l) addr
    Admitted hm pos (quotient n I bs) n d s g p (rearrange mid) bills

theorem funded [DecidableEq S] (hm : 0<m) (hn : 513 ≤ n) (b : Packed L a plain)
    (s : Schedule S) (nd : s.entries.Nodup) (z : Adaptive)
    (seen : Occurs g b.path.built.path) (hl : batches bs ∈ a.lists) :
    Funded hm n d s nd g ((ledger hm hn z g).map (fun _ => boardPrice n s.size)) := by
  intro I u copies pos room p l addr mid
  exact general s (limit n s.size) (boardPrice n s.size) (fun _ c =>
     ⟨c,fun _ hr rs nd => bill_table s c hr rs nd⟩)
    hm hn pos _ z g p (rearrange mid)
    (actual hm b seen hl copies pos s nd room p)
end ThinMatmul.ChainRows.Prefix.Outer
