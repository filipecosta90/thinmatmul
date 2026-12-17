import TiltMeshUnroll
import TiltMeshAlign

/-! Execute a route of asymmetrically financed groups. Each active
program is lifted across all spectators on the same physical arrays. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5300
set_option cleanup.letToHave false
namespace ThinMatmul.Aspect.Scale
open SmoothOrders SingleRun IntegralPlain IntegralList GroupedCopies ShortListScale
open Population (ell ell_lower ell_pos)
open GroupedRect.Combine (Batch)
namespace Engine
variable {n I x y k C d : ℕ} {gs : Lists}
local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))

open scoped ThinMatmul.ChainRows.MoverEq
open IntegralAlgebra ChainRows
open PackedFourier (played carry terminal live)
open PackedBranch (Shapes Dots config batches Group Job)
open MultiState (Config)
open MultiTensor (Restriction)
open GroupSize (Regular)
open Loan (trace roll pay)
attribute [local csimp] Runtime.updates refund_eq withdraw_eq balance_eq

variable {m D Q H p s : ℕ} {F G : Shapes s} {ts : List Loan}
  {w : needed n gs → ℕ}
  (res : Reserved n H (lengthAt n gs) p m w)
  (r : Arrays (K res.1))
  (good : ∀ l ∈ gs, admissible n l)

def Handles (D Q : ℕ) (r : Arrays (K res.1)) : Type :=
  ∀ {t : ℕ} {bs : List (List Job)} {V : Dots} {U W : Shapes t}
    (g : Group t (n^50) bs V U W) (pos : 0 < n^50)
    (hl : batches bs ∈ gs) (J : ℕ)
    (_ : ∀ l ∈ bs, ∀ j ∈ l, (j.p+3)*(j.p+1) ≤ Q ∧ 2*(j.p+1) ≤ 2^(n^29))
    (ok : admissible n (batches bs)),
    r.Compiled n D 7 Q Q (n^29) r.h (fee n (batches bs))
      (played g J pos ok (padded_group res (batches bs) hl) (Recover.Direct.reader res.1))

variable [DecidableEq r.X] [DecidableEq r.Y] [DecidableEq r.Z]
set_option maxHeartbeats 1800000
def walk {ts : List Loan} {F G : Shapes s} (hn : 513 ≤ n) (bound : Fits n Q ts) (hi : 0 < I) (hx : 0 < x) (hy : 0 < y) (hk : 0 < k) (supply : Handles res D Q r) (f : Route s n ts F G) (reg : Regular F)
    (mem : ∀ l ∈ trace ts, l ∈ gs) (J : ℕ) (V : Dots)
    (post : Nonempty (Restriction ((config (SingleRun.run n J (trace ts)) (roll n V ts) G).tensor (K res.1))
      (OuterBlocks.simultaneous (K res.1) I x y k))) (i : r.Placed ((config J V F).tensor (K res.1))) :
    Σ j : r.Placed ((config (SingleRun.run n J (trace ts)) (roll n V ts) G).tensor (K res.1)),
      {t : Arrays.Triple r Q Q // Arrays.Runs t n D 7 (n^29) (bill n ts) i j
      (f.play (by omega) (fun l h => good l (mem l h))
        (fun l h => padded_group res l (mem l h)) J V (Recover.Direct.reader res.1))} := by
  match ts,F,G,f with
  | _,_,_,.done => exact ⟨i,Arrays.startRun (n:=n) (d:=D) (C:=7) (P:=Q) (Q:=Q) (B:=n^29) _ i i⟩
  | _,_,_,@Route.step _ _ a b bs U W L ts T π E g tail =>
    let t := Loan.mk a bs L
    let j := SingleRun.issued n J (batches bs)
    let u := pay n V t
    let mid := config j u (π.join W E)
    have np : 0 < n := by omega
    have hl := mem (batches bs) List.mem_cons_self
    have mem' : ∀ l ∈ trace ts, l ∈ gs := fun l h => mem l (List.mem_cons_of_mem _ h)
    have after : Nonempty (Restriction (mid.tensor (K res.1)) (OuterBlocks.simultaneous (K res.1) I x y k)) := by
      obtain ⟨z⟩ := post
      exact ⟨(tail.play np (fun l h => good l (mem' l h))
        (fun l h => padded_group res l (mem' l h)) j u (Recover.Direct.reader res.1)).thenDo z⟩
    have r₀ := (GroupSize.joined ..).mp reg
    have reg' : Regular (π.join W E) := (GroupSize.joined ..).mpr ⟨r₀.1.group g,r₀.2⟩
    have p₀ := GroupSize.positive (Classical.choice after) (BudgetTransfer.Packed.nonzero res.1) hi hx hy hk
    have limits := GroupSize.sizes (carry π E V (played g J (Nat.pow_pos np) (good _ hl) (padded_group res _ hl) (Recover.Direct.reader res.1))) (BudgetTransfer.Packed.nonzero res.1) reg' p₀
    have room := i.fits (Config.distinct _)
    let z : r.Placed (mid.tensor (K res.1)) :=
      Arrays.allocate r _ ⟨(Nat.mul_le_mul_left _ limits.1).trans room.1,
        (Nat.mul_le_mul_left _ limits.2.1).trans room.2.1,
        (Nat.mul_le_mul_left _ limits.2.2).trans room.2.2⟩
    let active := supply g (Nat.pow_pos np) hl J (bound t List.mem_cons_self) (good _ hl)
    let initial := Arrays.Mover.exportGroup π E V (played g J (Nat.pow_pos np) (good _ hl) (padded_group res _ hl) (Recover.Direct.reader res.1)) i z r.h room reg' p₀ active
    have endfit : Fits n Q ts := fun t' ht => bound t' (List.mem_cons_of_mem t ht)
    let rest := walk hn endfit hi hx hy hk supply tail reg' mem' j u post z
    exact ⟨rest.1,initial.val.seq rest.2.val,initial.property.seq rest.2.property⟩

end Engine
end ThinMatmul.Aspect.Scale
