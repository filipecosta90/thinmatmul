import PrintBranch

/-! Empty passive schedules need no instructions. Nonempty schedules
use their first listed row as the common reference. -/
set_option autoImplicit false
set_option maxRecDepth 6400
set_option maxHeartbeats 1100000
set_option cleanup.letToHave false
namespace ThinMatmul.ChainRows.Prefix.Machine.Space
open IntegralAlgebra IntegralLayers WindowPower BudgetTransfer
open ReaderPolicy (WindowData)
open Initial (radius reserve)
open PackedHistory (History Batch)
open VectorBranch (On Selected)
open SingleRun.Spare (reserved)
open ColumnX (padded)
open Panel (total)
open SmoothOrders (commonBits)
open Population (ell)
open MultiTensor (delta)
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m n D C P B Q r h τ : ℕ} {hm : 0 < m} {A T S X Y : Type}
    {s : Schedule S} {u : Limit} {g : T → ℚ}
variable {xs : List X} {ys : List Y} {l : List Batch} {F : History l → Y → X → K hm} {a : ℕ}


@[macro_inline] def Recipe.parallel [DecidableEq X] [DecidableEq Y] [DecidableEq S]
    (z : Recipe n D xs ys F) (hn : 513 ≤ n) (hd : D ≤ n^5)
    (order : m ≤ 2^commonBits n) (ha : 38 ≤ a) (hs : s.entries.Nodup) (hy : ys.Nodup)
    (wide : Machine.width n ≤ P) (room : Room l xs ys) :
    RunsParallel n D 7 P (n^29) s (blockLimit n a []) xs ys F := by
  intro A e sa na p emb dst
  match h : sa.entries with
  | j::_ => exact z.active hn hd order ha hs hy wide sa na p j emb dst
  | [] =>
    refine ⟨liftRooms room p dst,⟨[],[]⟩,⟨Nat.zero_le _,Nat.zero_le _,?_,?_⟩,?_⟩
    · simp [cleared]
    · intro _
      exact ⟨Graded.empty ..,rfl,rfl,Nat.zero_le _⟩
    · intro _ _ j
      exact False.elim (List.not_mem_nil (h ▸ sa.covers j))

end ThinMatmul.ChainRows.Prefix.Machine.Space
