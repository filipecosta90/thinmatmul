import ChainWalk
namespace ThinMatmul.ChainRows
open IntegralAlgebra (K)
open PackedFourier (Ticket Chain Orders trace roll live terminal)
open PackedBranch (Dots Shapes config Group)
open SingleRun (admissible)
open GroupSize (Regular)
open MultiState (Config)
noncomputable section
variable {m n d C P Q B s : ℕ} {hm : 0 < m}
  {F G : Shapes s} {ts : List Ticket}
  {r : Arrays (K hm)} {fee : Ticket → Limit} {J x y k : ℕ}

set_option maxHeartbeats 500000 in
theorem whole (p : Chain s n ts F G) (hn : 0 < n)
    (small : ∀ l ∈ trace ts, admissible n l)
    (supply : ∀ l ∈ trace ts, Orders (K hm) n l) (reader : Group.Reader (K hm))
    (I : ℕ) (V : Dots) (reg : Regular F)
    (copies : J ≤ SingleRun.run n I (trace ts)) (rows : x ≤ roll n V ts 1)
    (cols : y ≤ roll n V ts 2) (inner : k ≤ roll n V ts 0) (h : live G)
    (room : Room r s ((config I V F).tensor (K hm)) (OuterBlocks.simultaneous (K hm) J x y k))
    (ready : Each r s n d C P Q B fee ((config I V F).tensor (K hm))
      (OuterBlocks.simultaneous (K hm) J x y k) ts p hn small supply reader) :
    ∃ i j, r.Computes n d C P Q B (bill fee ts + wiring) i j
      ((p.play hn small supply I V reader).thenDo
        (terminal (config (SingleRun.run n I (trace ts)) (roll n V ts) G) copies rows cols inner h)) := by
  classical
  let D := config I V F
  let E := config (SingleRun.run n I (trace ts)) (roll n V ts) G
  let ident := MultiTensor.Restriction.pass (D.distinct (K:=K hm))
  let f := p.play hn small supply I V reader
  let crop := terminal (K:=K hm) E copies rows cols inner h
  let i := r.positions _ (room D reg ident (f.thenDo crop))
  let j := r.positions _ (room E (reg.chain p) f crop)
  obtain ⟨k,hk⟩ := Arrays.terminal_run (n:=n) (d:=d) (C:=C) (P:=P) (Q:=Q) (B:=B)
    E copies rows cols inner h j
  exact ⟨i,k,(walk room p hn small supply reader ready I V reg ident crop i j).seq hk⟩

end
end ThinMatmul.ChainRows
