import OuterEmpty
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
open BudgetTransfer (Packed)
open PackedFourier (loan)
open PackedRestriction (tags Wire wires Dimensions)
open MultiState (Coord schedule schedule_nd Shape)
open ColumnX (grid padded)
open SingleRun (Three radix columns)
variable {F G : Shapes t} {μ L u : ℕ} {plain : Bool} {a : Three n d μ}
    {g : Group t (n^50) bs (loan t n) F G}


def limit (n B : ℕ) :=
  entryCost B B + 2*n*(count (n^100+n^6) B B+4)+12

theorem limit_poly {x y : ℕ → ℕ} (px : Poly x) (py : Poly y) :
    Poly (fun i => limit (x i) (y i)) := by
  have c := Poly.constant
  have a := ((((c 6).mul py).add (c 5)).add (((c 12).mul py).add (c 21))).add (c 10)
  exact (a.add (((c 2).mul px).mul ((count_poly ((px.power 100).add (px.power 6)) py py).add
    (c 4)))).add (c 12)

attribute [local csimp] LiveCap.Computed.Storage.returned_compiled
def actual [DecidableEq S] (hm : 0<m) (b : Packed L a plain)
    (seen : Occurs g b.path.built.path) (hl : batches bs ∈ a.lists)
    (copies : 0 < SingleRun.issued n I (batches bs)) (pos : 0 < n^50)
    (s : Schedule S) (nd : s.entries.Nodup)
    (room : padded n d*u*(Flow.rows I (loan t n) F).length ≤ s.size)
    (p : School n u (batches bs) → History (batches bs)) :
    let l := batches bs
    letI : DecidableEq (On (Flow.rows I (loan t n) F)) :=
      inferInstanceAs (DecidableEq (On (schedule I (loan t n 2) (loan t n 1) (Shape.x ∘ F))))
    let addr : Ports (padded n d*u) (Flow.rows I (loan t n) F) S :=
      serial ((Schedule.fin _).pair (keys _)) s ⟨place _ s nd room⟩
    let mid := subarray (R:=grid n l) (d:=columns (radix n) l) (tags (radix n) l) addr
    Files hm pos (quotient n I bs) (padded n d) (limit n s.size) g p (rearrange mid) := by
  intro l addr mid
  by_cases hi : I ≤ s.size
  · have z : height (batches bs) ≤ n^100+n^6 := by
      have e := length_bound b hl
      have a : 1+mass (batches bs) ≤ n^100 := b.batch_sum hl
      unfold height
      omega
    have k := (rank_budget copies).2.trans hi
    let base : Built (rearrange (N:=padded n d) (u:=u) mid) (entryCost s.size I) :=
      firstFile (H:=padded n d) (N:=u) (l:=l) (d:=columns (radix n) l) (L:=grid n l)
        (I:=I) (a:=Shape.x ∘ F) (w:=loan t n 2) (v:=loan t n 1)
        s nd ⟨place _ s nd room⟩ (radix n)
    refine construct hm pos _ _ _ _ _ s g p base z k ?_
    have len := blocks_bound b seen
    unfold limit entryCost
    gcongr
  · exact emptyFile hm pos _ _ _ g p _ (fun x =>
      no_keys (F:=F) s addr hi ((finProdFinEquiv (x.1,x.2.1.1)),
        (reindex (I:=I) (a:=Shape.x ∘ F) (w:=loan t n 2) (v:=loan t n 1)
          (L:=grid n l) (d:=columns (radix n) l) (js:=tags (radix n) l)
          (x.1,x.2.2,x.2.1.2)).out.2))
end ThinMatmul.ChainRows.Prefix.Outer
