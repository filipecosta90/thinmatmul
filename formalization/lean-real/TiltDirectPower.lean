import TiltDirectLoad
/-! Node charges for the tensor recursion and the batched copy calls. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5900

namespace ThinMatmul.BudgetTransfer.Flat.Data
open ShortListScale IntegralLayers IntegralAlgebra IntegralList
open GroupedCopies WindowPower StoppedList
open PowerDigits (wire block tensor)
variable {I x y k m n q t d C M : ℕ} (a : Data I x y k m)

open GroupedRect GroupedRect.Combine
open Transpose ScanCircuit FiniteFormula
open RawPort RawPort.Vector
open BoundedBank (Allowed)
open PowerDigits (wire block)
variable {ok : E m → Prop} {Z u v : ℕ}
set_option cleanup.letToHave false

local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))

def poweredBill (Z t : ℕ) := powerCost (seedBill Z) (digits Z) t

def powered_program (allowed : ∀ f ∈ a.X, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, ok e.2)
    (pad : a.layout.slots.size ≤ a.layout.orig.size*a.D) (s : Fits I x y k)
    (ht : 0 < t) (bound : t ≤ Z) (hi : I^t ≤ Z) (xx : x^t ≤ Z) (yy : y^t ≤ Z)
    (hs : a.s^t ≤ Z) (pos : 0 < a.s) :
    Program (a.power_left allowed pad t ht).1 (poweredBill Z t) := by
  have xp := s.nonempty.trans_le (le_min_iff.mp s.fits).1
  have yp := s.nonempty.trans_le (le_min_iff.mp s.fits).2
  have gi : Guard Z t I := ⟨s.copies,bound,hi,(Nat.le_self_pow ht.ne' _).trans hi⟩
  have gx : Guard Z t x := ⟨xp,bound,xx,(Nat.le_self_pow ht.ne' _).trans xx⟩
  have gy : Guard Z t y := ⟨yp,bound,yy,(Nat.le_self_pow ht.ne' _).trans yy⟩
  have gs : Guard Z t a.s := ⟨pos,bound,hs,(Nat.le_self_pow ht.ne' _).trans hs⟩
  have gen := a.single_program allowed pad s gs.base pos
  unfold power_left
  generalize a.single_left allowed pad = raw at gen ⊢
  obtain ⟨L,cost,hl,ev⟩ := raw
  dsimp only at gen ⊢
  have code := RawPort.Vector.powered (wire a.s) (block I x y) a.leftMatrix L hl ev t
    ht gen (RawPort.Vector.triple gi gx gy) (RawPort.Vector.single gs)
  generalize PowerDigits.Compute.network_allowed (wire a.s) (block I x y) a.leftMatrix L hl ev t = next at code ⊢
  obtain ⟨N,_,_,_⟩ := next
  exact code

def firstBill (Z t u v : ℕ) :=
  let w := 1+u*v*(poweredBill Z t+1+1)
  cap w + (w+1)

def first_program (allowed : ∀ f ∈ a.X, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, ok e.2)
    (pad : a.layout.slots.size ≤ a.layout.orig.size*a.D) (s : Fits I x y k)
    (ht : 0 < t) (bound : t ≤ Z) (hi : I^t ≤ Z) (xx : x^t ≤ Z) (yy : y^t ≤ Z)
    (hs : a.s^t ≤ Z) (pos : 0 < a.s) (u v : ℕ) :
    FirstRun (a.first_raw allowed pad t ht u v).1 (firstBill Z t u v) := by
  have gen := a.powered_program allowed pad s ht bound hi xx yy hs pos
  unfold first_raw
  generalize a.power_left allowed pad t ht = raw at gen ⊢
  obtain ⟨L,cost,hl,ev⟩ := raw
  dsimp only at gen ⊢
  let ready := fun (A : Addressed.Safe ok (Inputs u v (I^t) (x^t) (y^t)))
      (ready : ∀ i, A.Has (fun X => X i)) =>
    (show A.Builds (2*((grid u v).entries.length * L.cost)) (fun V => ∀ p : Grid u v, ∀ i : Fin (a.s^t),
        V.Has (fun X => sumOn (blocks (I^t) (x^t) (y^t)).entries
          (fun j => (a.wideList t).extra i j * X (p,j)))) from by
      obtain ⟨B,b,k,out⟩ := A.calls (grid u v).entries L (fun X p i => X (p,i))
        (fun p _ i => ready (p,i)) hl
      refine ⟨B,b,k,?_⟩
      intro p i
      refine Eq.mp (congrArg B.Has ?_) (out p ((grid u v).covers p) i)
      exact funext fun X => ev (fun j => X (p,j)) i)
  let S := (grid u v).pair (blocks (I^t) (x^t) (y^t))
  have nd : S.entries.Nodup := Dense.distinct_pair _ _ grid_nd blocks_nd
  let A := Addressed.Safe.start ok S nd
  let read := RawPort.calls A (grid u v).entries L (fun X p i => X (p,i))
    (fun p _ i => Addressed.Safe.initial ok S nd (p,i)) hl (beginBank ok S nd)
    gen.code (fun p _ i => RawPort.Read.ret _)
  have run := firstNetwork (p:=1) (q:=(grid u v).entries.length*(poweredBill Z t+1+1))
    (a.wideList t) ready (by
      refine ⟨read.1,?_⟩
      intro p i
      exact (read.2 p ((grid u v).covers p) i).cast (by
        symm
        apply mp_val
        exact funext fun X => ev (fun j => X (p,j)) i))
  have e : firstBill Z t u v = cap (1+(grid u v).entries.length*(poweredBill Z t+1+1)) + (1+(grid u v).entries.length*(poweredBill Z t+1+1)+1) := by
    rw [show (grid u v).entries.length = u*v from grid_size ..];rfl
  rw [e]
  exact run

end ThinMatmul.BudgetTransfer.Flat.Data
