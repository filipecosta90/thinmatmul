import TiltMeshRank
import TiltMeshSheet
set_option autoImplicit false
set_option cleanup.letToHave false
set_option maxRecDepth 5400
set_option maxHeartbeats 3200000

namespace ThinMatmul.Aspect.Scale.Engine
open ChainRows
open IntegralAlgebra
open PackedRestriction (Wire wires tags box box_nd)
open PackedHistory (Batch all)
open PackedFourier (auxOn played)
open PackedBranch (Shapes Dots Job Group batches config times volume finalDots)
open SingleRun (Lists columns radix)
open Population (ell)
open SmoothOrders (Reserved needed lengthAt)
open IntegralAlgebra.ColumnX (grid)
open Body (wiresOf)
open scoped ThinMatmul.ChainRows.MoverEq
attribute [local csimp] ChainRows.Runtime.updates Recover.update
variable {m n D I Q t H p s : ℕ} {hm : 0 < m}
  {gs : Lists} {w : needed n gs → ℕ}
  (hn : 513 ≤ n) (hd : n*Population.r n*ell n ≤ D) (groups : Brief n gs)
  (res : Reserved n H (lengthAt n gs) p m w)
  {bs : List (List Job)} {V : Dots} {U W : Shapes t}
  (g : Group t s bs V U W) (pos : 0 < s)
  (hl : batches bs ∈ gs) (small : m ≤ 2^(n^29))
  (r : Arrays (K res.1)) [DecidableEq r.X] [DecidableEq r.Y] [DecidableEq r.Z] (track : r.track = false)
  (width : BodyColumns.width D ≤ Q)
  (fit : ∀ l ∈ bs, ∀ j ∈ l, (j.p+3)*(j.p+1) ≤ Q ∧ 2*(j.p+1) ≤ 2^(n^29))
  (good : SingleRun.admissible n (batches bs))

private theorem change_copies {A : MultiTensor.Tensor (K hm)}
    {Z : ℕ → MultiTensor.Tensor (K hm)} {r : Arrays (K hm)}
    {n D C P Q B h : ℕ} {w : Limit} {i j : ℕ}
    (e : i = j) (d : MultiTensor.Restriction A (Z i) = MultiTensor.Restriction A (Z j))
    (u : MultiTensor.Restriction A (Z i)) :
    r.Compiled n D C P Q B h w u =
    r.Compiled n D C P Q B h w (d.mp u) := by
  subst j
  rfl

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1500000 in
def activePlayed :
    r.Compiled n D 7 Q Q (n^29) r.h
      (fee n (batches bs))
      (played g I pos good (padded_group res (batches bs) hl) (Recover.Direct.reader res.1)) := by
  have castType : (r.Compiled n D 7 Q Q (n^29) r.h
      (fee n (batches bs))
      (g.byRank I pos (SingleRun.radix_size n).1 (SingleRun.columns_spec.mpr le_rfl) good
        (auxOn (radix n) (batches bs) (SingleRun.right n (batches bs))
          (padded_group res (batches bs) hl).q (padded_group res (batches bs) hl).room
          (padded_group res (batches bs) hl).cap) (Recover.Direct.reader res.1))) =
    r.Compiled n D 7 Q Q (n^29) r.h
      (fee n (batches bs))
      (played g I pos good (padded_group res (batches bs) hl) (Recover.Direct.reader res.1)) := by
    let l := batches bs
    let o := padded_group res l hl
    let L := SingleRun.right n l
    let Z := fun i => (config i
      (times (finalDots s bs V) (volume (columns (radix n) l) L)) W).tensor (K res.1)
    let x := (auxOn (radix n) l L o.q o.room o.cap).terms
    let y := SingleRun.price n l
    let z := (l.map Batch.M).prod
    have h₁ : I/x*(all l).length = I/y*(all l).length :=
      congrArg (fun a => I/a*(all l).length)
        (PackedFourier.scheduled (radix n) l L o.q o.room o.cap)
    have h₂ : I/y*(all l).length = I/y*z := congrArg (I/y*·) (PackedHistory.all_length l)
    have h₃ : I/y*z = z*(I/y) := Nat.mul_comm ..
    have f : (r.Compiled n D 7 Q Q (n^29) r.h
        (fee n (batches bs))
        (g.byRank I pos (SingleRun.radix_size n).1 (SingleRun.columns_spec.mpr le_rfl) good
          (auxOn (radix n) l L o.q o.room o.cap) (Recover.Direct.reader res.1))) =
      r.Compiled n D 7 Q Q (n^29) r.h
        (fee n (batches bs))
        (played g I pos good o (Recover.Direct.reader res.1)) := by
      unfold played
      refine Eq.trans ?_ (change_copies (Z:=Z) h₃ _ _)
      refine Eq.trans ?_ (change_copies (Z:=Z) h₂ _ _)
      exact change_copies (Z:=Z) h₁ _ _
    exact f
  apply castType.mp
  exact activeRank hn hd groups res g pos hl small r track width fit good

end ThinMatmul.Aspect.Scale.Engine


