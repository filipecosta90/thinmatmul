import OuterActual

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

open IntegralAlgebra.Initial (radius reserve)
open IntegralAlgebra.Initial.Replay.GradeMeter (ChartSlot number number_ok size_le)
open ColumnX (padded)
open Machine.Space (Board)

/-- A common per-operation margin for tuples, ordinal tests, and
three wire comparisons. The first two parameters bound the total
job heights and the physical slot count. -/
def margin (n B : ℕ) :=
  1024 * (n^100 + n^6 + B + 64)^6

def boardPrice (n B : ℕ) := B * (margin n B * limit n B)

theorem boardPrice_poly {x y : ℕ → ℕ} (px : Poly x) (py : Poly y) :
    Poly (fun i => boardPrice (x i) (y i)) := by
  have k := Poly.constant
  have w := (k 1024).mul (((((px.power 100).add (px.power 6)).add py).add (k 64)).power 6)
  exact py.mul (w.mul (limit_poly px py))

theorem boardPrice_mono {n' B' : ℕ} (hn : n ≤ n') (hb : B ≤ B') :
    boardPrice n B ≤ boardPrice n' B' := by
  unfold boardPrice margin limit entryCost count
  gcongr

variable {p : Cells (padded n d) A xs ↪ S}

def getRow (b : Built p N) (hr : r ≤ reserve n d) (x : ChartSlot n d r A xs) : Bill S :=
  b.read (number hr x).out

theorem getRow_eq (b : Built p N) (hr : r ≤ reserve n d) (x : ChartSlot n d r A xs) :
    (getRow b hr x).out = ((Machine.Space.fit hr).trans p) x := by
  rw [getRow,b.ok,(number_ok ..).1]
  rfl

theorem bill_table (all : Schedule S) (b : Built p (limit n all.size))
    (hr : r ≤ reserve n d) (rs : Schedule (ChartSlot n d r A xs)) (nd : rs.entries.Nodup) :
    rs.entries.map (fun x => (getRow b hr x).out) =
      rs.entries.map ((Machine.Space.fit hr).trans p) ∧
    rs.total (fun x => margin n all.size * (getRow b hr x).fee) ≤ boardPrice n all.size := by
  constructor
  · exact congrArg (fun e => rs.entries.map e) (funext (getRow_eq b hr))
  · exact (Schedule.total_le _ _ (fun i => Nat.mul_le_mul_left _ (b.bound _))).trans
      (Nat.mul_le_mul_right _ (size_le all rs ((Machine.Space.fit hr).trans p) nd))
end ThinMatmul.ChainRows.Prefix.Outer
