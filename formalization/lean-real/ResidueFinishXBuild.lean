import ResidueFinishXCRTPrice

/-! Reconstruct every wire of the actual printed group from the phase
tables and the original pair of grid assignments. The zero-copy case
does not allocate any unused copy or Fourier axes. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7600
namespace ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
open PackedRestriction (wires)
open SingleRun (Three radix)
open SingleRun.Spare (reserved)
open SmoothOrders (Reserved needed lengthAt commonBits paddedAt)
open PackedHistory (Batch)
open PackedBranch (Shapes)
open PackedFourier (Ticket)
open ColumnX (GridAddr padded grid supply makeActual mask)
open Initial.Replay.GradeMeter (gridForm)
open Population (ell)
variable {m n D N b M H p : ℕ} {B : Type} {a : Three n D M} {ts : List Ticket}
  {F G : Shapes (2*D)} {w : needed n a.lists → ℕ}
  (b₀ : Prepared n D M a ts F G)
  (res : Reserved n H (lengthAt n a.lists) p m w)
  {l : List Batch} (hl : l ∈ a.lists)

open Initial.Replay.GradeMeter (program combine dims)

def splitSizes (fs : List Summary) := (fs.map (fun f => f.dims)).tail.reverse

theorem split_program {hm : 0 < m} (ls : List (Axes hm)) (b : ℕ) :
    (Initial.Replay.GradeMeter.program n D ls b).map (fun f => f.dims) = [] :: (ls.map dims).reverse := by
  induction ls generalizing b with
  | nil => rfl
  | cons l ls ih =>
    rw [Initial.Replay.GradeMeter.program,Initial.Replay.GradeMeter.combine,List.map_append,ih,List.map_cons,List.map_cons,List.reverse_cons]
    rfl

theorem split_eq {hm : 0 < m} (ls : Axes hm) :
    splitSizes (subgroups n D b ls) = (BlockVariance.parts (D*ell n^2) ls).map dims := by
  rw [splitSizes,subgroups,split_program,List.tail_cons,List.reverse_reverse]

variable (small : m ≤ 2^commonBits n)
    (e : B ≃ Fin b) (src dst : GridAddr B n D (grid n l) (SingleRun.columns (radix n) l) ↪ Fin N)
    (enough : b*padded n D*(wires (grid n l) (SingleRun.columns (radix n) l)).length ≤ N)

def emptyCables (N : ℕ) : ℕ → List (Cables N)
  | 0 => [(fun _ => none,fun _ => none)]
  | t+1 => emptyCables N t ++ [(fun _ => none,fun _ => none)]

theorem zero_draw (n D N : ℕ) (ls : List (List ℕ)) (s t : List ℕ) :
    draw n D N ls 0 s t = emptyCables N ls.length := by
  induction ls generalizing s t with
  | nil => rfl
  | cons l ls ih =>
    simp only [draw,Nat.zero_mul,ih,List.length_cons,emptyCables]
    rfl

def safeDraw (n D N : ℕ) (ls : List (List ℕ)) (b : ℕ) (s t : List ℕ) :=
  if b=0 then emptyCables N ls.length else draw n D N ls b s t

theorem safeDraw_eq (n D N : ℕ) (ls : List (List ℕ)) (b : ℕ) (s t : List ℕ) :
    safeDraw n D N ls b s t = draw n D N ls b s t := by
  unfold safeDraw
  split
  · subst b; exact (zero_draw ..).symm
  · rfl

def crtWires :=
  let r := BodyColumns.actual b₀ res hl small
  let s := supply res hl
  let cap := (padded_group res l hl).cap
  safeDraw n D N (splitSizes (tickets b₀ res hl small b)) b
    (publicBoundary s r cap e src true) (publicBoundary s r cap e dst false)

theorem crt_build :
    Finished res.1 n D (tickets b₀ res hl small b) (crtWires b₀ res hl small e src dst)
      (product m ((padded_group res l hl).P 1) (SingleRun.columns (radix n) l))
      (mask (padded_group res l hl).cap e dst) (makeActual b₀ res hl small e src dst enough).val.fs ∧
    initialCost m n D N (SingleRun.columns (radix n) l) b (padded_group res l hl).P +
       totalComponent b₀ res hl small b N ≤
      prepPrice m D N + expense m n D (ColumnX.count n (paddedAt w) l) N := by
  have count : SingleRun.columns (radix n) l ≤ 27*D := by
    have z := (ColumnX.one_group (n:=n) hl).trans (ColumnX.narrow b₀)
    omega
  refine ⟨?_,Nat.add_le_add (initial_le (padded_group res l hl).cap count enough)
    (total_charge b₀ res hl small e src dst enough)⟩
  have z := grid_build (supply res hl) (BodyColumns.actual b₀ res hl small) (BodyColumns.room res hl)
    (padded_group res l hl).cap b₀.hn b₀.hu small (ColumnX.positive b₀) (ColumnX.bits b₀ hl)
    e src dst enough
  unfold makeActual crtWires tickets
  rw [safeDraw_eq,Initial.Replay.GradeMeter.cast_value,split_eq]
  · exact z
  · rw [← ColumnX.counts res hl]
end ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
