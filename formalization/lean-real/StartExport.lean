import StartProgram
import SeedBuilt

/-! Supply the exact initial root component of every stored page. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option cleanup.letToHave false
namespace ThinMatmul.BudgetTransfer.Flat
open IntegralAlgebra.Initial SmoothOrders SingleRun
variable {μ n d L m p C : ℕ} {a : Three n d μ} {plain : Bool}
  (b : Packed L a plain) {w : needed n a.lists → ℕ}
  (R : Reserved n (2^maxBits n) (lengthAt n a.lists) p m w)

@[macro_inline] def startRows (C : ℕ) : Start b R C :=
  let z := Replay.all L n d R
  ⟨z.fs,z.bs,fun _ =>
    let k := b.path.built
    let e := Replay.all_ok R L k.hn k.hu
    ⟨e.fs,e.bs⟩⟩

open ShortListScale
def rootProgram {hn : 513 ≤ n} {j : Fin (n+1)} (hl : 184921 ≤ L) (hd : Φ n ≤ d)
    (hu : d ≤ n^5) (g : Marks hn d L j) (i : choices n) :
    Start (plan hl hd hu g) (code hd hu i) (scaleCost L) :=
  startRows _ _ _

end ThinMatmul.BudgetTransfer.Flat
