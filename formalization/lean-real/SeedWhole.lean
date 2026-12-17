import SeedWalk
set_option autoImplicit false
set_option maxRecDepth 5200
namespace ThinMatmul.ChainRows.Assemble
open IntegralAlgebra (K)
open PackedFourier (Ticket Chain Orders trace roll live terminal)
open PackedBranch (Dots Shapes config Group)
open SingleRun (admissible)
open GroupSize (Regular)
open MultiState (Config)
open scoped ThinMatmul.ChainRows.MoverEq
open ThinMatmul.ChainRows.Runtime
attribute [local csimp] updates returned paid run_eq width_eq storage_eq
open PackedBranch.Parallel (Flow)
variable {m n d C P Q B s : ℕ} {hm : 0 < m}
  {F G : Shapes s} {ts : List Ticket}
  {r : Arrays (K hm)} {fee : Ticket → Limit} {J x y k : ℕ}

variable [DecidableEq r.X] [DecidableEq r.Y] [DecidableEq r.Z]
set_option maxHeartbeats 1600000 in
def full (p : Chain s n ts F G) (hn : 0 < n)
    (small : ∀ l ∈ trace ts, admissible n l)
    (supply : ∀ l ∈ trace ts, Orders (K hm) n l) (pick : Flow.Crop.Selector (K hm))
    (I : ℕ) (V : Dots) (reg : Regular F)
    (copies : J ≤ SingleRun.run n I (trace ts)) (rows : x ≤ roll n V ts 1)
    (cols : y ≤ roll n V ts 2) (inner : k ≤ roll n V ts 0) (h : live G)
    (room : Room r s ((config I V F).tensor (K hm)) (OuterBlocks.simultaneous (K hm) J x y k))
    (ready : Steps r s n d C P Q B fee ((config I V F).tensor (K hm))
      (OuterBlocks.simultaneous (K hm) J x y k) ts p hn small supply (Flow.Crop.reader pick)) :
    Σ (i : r.Placed ((config I V F).tensor (K hm)))
      (j : r.Placed (OuterBlocks.simultaneous (K hm) J x y k)),
      {t : Arrays.Triple r P Q // Arrays.Runs t n d C B (bill fee ts + wiring) i j
      ((p.play hn small supply I V (Flow.Crop.reader pick)).thenDo
        (terminal (config (SingleRun.run n I (trace ts)) (roll n V ts) G) copies rows cols inner h))} := by
  let D := config I V F
  let E := config (SingleRun.run n I (trace ts)) (roll n V ts) G
  let i := Arrays.allocate r (D.tensor (K hm)) (room D reg (MultiTensor.Restriction.pass (D.distinct (K:=K hm))) ((p.play hn small supply I V (Flow.Crop.reader pick)).thenDo (terminal E copies rows cols inner h)))
  let j := Arrays.allocate r (E.tensor (K hm)) (room E (reg.chain p) (p.play hn small supply I V (Flow.Crop.reader pick)) (terminal E copies rows cols inner h))
  let last := Arrays.endRun (n:=n) (d:=d) (C:=C) (P:=P) (Q:=Q) (B:=B)
    E copies rows cols inner h j
  let run := journey room p hn small supply pick ready I V reg ⟨MultiTensor.Restriction.pass (D.distinct (K:=K hm))⟩ ⟨terminal E copies rows cols inner h⟩ i j
  exact ⟨i,last.fst,run.val.seq last.snd.val,run.property.seq last.snd.property⟩

end ThinMatmul.ChainRows.Assemble
