import SeedAct
import ClockBill
import SeedTemplate
import LiveSelect

/-! Runtime equations for the dot updates, independent of the sparse
maps being charged. Every change is a certified equality. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace ThinMatmul.ChainRows.Runtime
open PackedFourier
open PackedBranch (Dots Job)
open LiveCap.Inventory (target target_eq)
open BudgetTransfer (Packed)
open IntegralAlgebra (K Prepared)
open IntegralAlgebra.Initial (matrixRows MatrixSlot)
open SingleRun.Spare (reserved)

def update (H : ℕ) : List (List Job) → Dots → Dots
  | [],V => V
  | l::bs,V => update H bs (target l H V)

theorem updates : PackedBranch.finalDots = update := by
  funext H l
  induction l with
  | nil => funext; rfl
  | cons a l ih =>
    funext V
    rw [PackedBranch.finalDots,update,target_eq,ih]

attribute [local csimp] updates
def returns (s n : ℕ) (bs : List (List Job)) :=
  PackedBranch.times (PackedBranch.finalDots (n^50) bs (loan s n))
    (PackedBranch.volume (SingleRun.count n bs) (SingleRun.right n (PackedBranch.batches bs)))

theorem returned : SingleRun.returned = returns := rfl
attribute [local csimp] returned

def repay (n : ℕ) (V : Dots) (t : Ticket) :=
  PackedBranch.times (leftover V (loan t.size n)) (SingleRun.returned t.size n t.blocks)

theorem paid : PackedFourier.pay = repay := rfl
attribute [local csimp] paid

def run (n : ℕ) (V : Dots) : List Ticket → Dots
  | [] => V
  | t::ts => run n (pay n V t) ts

theorem run_eq : PackedFourier.roll = run := by
  funext n V ts
  induction ts generalizing V with
  | nil => rfl
  | cons t ts ih => rw [roll,run,ih]

def endWidth {μ n d : ℕ} (L : ℕ) (a : SingleRun.Three n d μ) :=
  BudgetTransfer.Flat.sideLength L a

theorem width_eq : @RunLoans.final = @endWidth := by
  funext n d μ L a i
  exact (BudgetTransfer.Flat.side_eq L a i).symm

def storage {μ : ℕ} {plain : Bool} {n d L m : ℕ} {a : SingleRun.Three n d μ}
    (b : Packed L a plain) (hm : 0 < m) (track : Bool := true) : Arrays (K hm) where
  X := MatrixSlot L n d
  Y := Fin (reserved n d) × Prepared.RootSlot L n b.roots
  Z := Fin (reserved n d) × Prepared.RootSlot L n b.roots
  sx := matrixRows L n d
  sy := Prepared.vectorSlots L n b.roots
  sz := Prepared.vectorSlots L n b.roots
  dx := b.layout.distinct
  dy := Prepared.vectorSlots_nd ..
  dz := Prepared.vectorSlots_nd ..
  h := reserved n d
  track := track

theorem storage_eq : @Packed.arrays = @storage := rfl

end ThinMatmul.ChainRows.Runtime
