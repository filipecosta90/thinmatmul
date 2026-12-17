import StraightActive
import ChainCarry
import ChainTerminal

namespace ThinMatmul.Aspect.Scale
open IntegralAlgebra
open ChainRows
open PackedFourier (played carry terminal live)
open PackedBranch (Shapes Dots config batches)
open MultiState (Config)
open MultiTensor (Restriction)
open SingleRun (Lists admissible)
open Population (ell)
open GroupSize (Regular)
open SmoothOrders (Reserved needed lengthAt)
open Loan (trace roll pay)
noncomputable section

def receipt (n : ℕ) (t : Loan) :=
  wiring+wiring+fee n (batches t.blocks)+wiring

def bill (n : ℕ) (ts : List Loan) := ts.foldr (fun t w => receipt n t+w) wiring

def Fits (n Q : ℕ) (ts : List Loan) := ∀ t ∈ ts, ∀ l ∈ t.blocks, ∀ j ∈ l,
  (j.p+3)*(j.p+1) ≤ Q ∧ 2*(j.p+1) ≤ 2^(n^29)

variable {m n D Q H p s I x y k : ℕ} {F G : Shapes s} {ts : List Loan}
  {gs : Lists} {w : needed n gs → ℕ}
  (hn : 513 ≤ n) (hd : n*Population.r n*ell n ≤ D) (groups : Brief n gs)
  (res : Reserved n H (lengthAt n gs) p m w)
  (small : m ≤ 2^(n^29))
  (r : Arrays (K res.1)) (track : r.track = false)
  (width : BodyColumns.width D ≤ Q)
  (bound : Fits n Q ts)
  (good : ∀ l ∈ gs, admissible n l)
  (hi : 0 < I) (hx : 0 < x) (hy : 0 < y) (hk : 0 < k)

set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

include hn hd groups small track width bound hi hx hy hk

theorem Route.walk (f : Route s n ts F G) (reg : Regular F)
    (mem : ∀ l ∈ trace ts, l ∈ gs) (J : ℕ) (V : Dots)
    (post : Restriction ((config (SingleRun.run n J (trace ts)) (roll n V ts) G).tensor (K res.1))
      (OuterBlocks.simultaneous (K res.1) I x y k)) (i : r.Placed ((config J V F).tensor (K res.1))) :
    ∃ j, r.Computes n D 7 Q Q (n^29) (bill n ts) i j
      (f.play (by omega) (fun l h => good l (mem l h))
        (fun l h => padded_group res l (mem l h)) J V) := by
  classical
  induction f generalizing J V with
  | done => exact ⟨i,Arrays.identity (Config.distinct _) i i⟩
  | @step a b bs U W L ts T π E g tail ih =>
    let t := Loan.mk a bs L
    let j := SingleRun.issued n J (batches bs)
    let u := pay n V t
    let mid := config j u (π.join W E)
    have np : 0 < n := by omega
    have hl := mem (batches bs) List.mem_cons_self
    let h := played g J (Nat.pow_pos np) (good _ hl) (padded_group res _ hl)
    let a₀ := carry π E V h
    have mem' : ∀ l ∈ trace ts, l ∈ gs := fun l h => mem l (List.mem_cons_of_mem _ h)
    let b₀ := tail.play np (fun l h => good l (mem' l h))
      (fun l h => padded_group res l (mem' l h)) j u
    let after := b₀.thenDo post
    have r₀ := (GroupSize.joined ..).mp reg
    have reg' : Regular (π.join W E) := (GroupSize.joined ..).mpr ⟨r₀.1.group g,r₀.2⟩
    have p₀ := GroupSize.positive after (BudgetTransfer.Packed.nonzero res.1) hi hx hy hk
    have limits := GroupSize.sizes a₀ (BudgetTransfer.Packed.nonzero res.1) reg' p₀
    have room := i.fits (Config.distinct _)
    let z : r.Placed (mid.tensor (K res.1)) :=
      r.positions _ ⟨(Nat.mul_le_mul_left _ limits.1).trans room.1,
        (Nat.mul_le_mul_left _ limits.2.1).trans room.2.1,
        (Nat.mul_le_mul_left _ limits.2.2).trans room.2.2⟩
    have active := active_played (I:=J) hn hd groups res g (Nat.pow_pos np) hl
      small r track width (bound t List.mem_cons_self) (good _ hl)
    have initial := Arrays.carry π E V h i z r.h room reg' p₀ active
    have endfit : Fits n Q ts := fun t' ht => bound t' (List.mem_cons_of_mem t ht)
    obtain ⟨last,price⟩ := ih endfit reg' mem' j u post z
    exact ⟨last,initial.seq price⟩

end
end ThinMatmul.Aspect.Scale
