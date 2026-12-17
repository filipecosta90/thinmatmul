import SeedChain
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 900000
namespace ThinMatmul.ChainRows
open IntegralAlgebra
open RootSteps (Slot load)
open StoppedList (Input)
open GroupedRect.Combine (blocks)
open PackedFourier (apart)
open BudgetTransfer (VectorLoad)
open IntegralLayers (raw exponent cleared)
variable {s c I J m H n d C Q B : ℕ} {X T : Type} {hm : 0 < m} {a b : ℕ}

@[macro_inline]
def vectorRun [DecidableEq T] [DecidableEq X] {w : Limit} (le : I ≤ H * J)
    (l : Schedule (Fin H × Slot T s c)) (nd : l.entries.Nodup) (wide : c ≤ Q)
    (xs : List X) (pick : T → (Fin s → ℕ) → X)
    (f : Input J a b → X → K hm)
    (i : Ports H xs (Fin H × Slot T s c)) (j : Ports H (blocks J a b).entries (Fin H × Slot T s c))
    (t : Ribbon hm (Fin H × Slot T s c) Q)
    (ok : t.Rated n d C B l false w ∧ Acts t.fs i j f) :
    {v : VectorLoad hm _ _ (Parallel.load le (fun z => load (C:=c) xs pick (f z))) c //
      v.slots.size = l.size ∧ v.Q = Q ∧ v.program.length ≤ (finish w).steps ∧
      exponent v.program ≤ (finish w).power ∧ ∀ t ∈ cleared v.program, EdgeBits m B t} := by
  let src := entry le j
  let u : Request H xs (Fin H × Slot T s c) := fun z => query xs pick z.1 z.2
  let a := t.bind le i j src u
  have h := ok.1.bind le i j src u
  refine ⟨⟨_,l,nd,Q,wide,Layer.Layout.identity,a.fs,src,?_⟩,rfl,rfl,h.depth,h.power,h.bits⟩
  intro x
  unfold a
  rw [basis,Ribbon.bind_run l le ok.2 src u]
  funext z
  exact query_eval xs pick z.1 z.2 (apart le x).1 (f (apart le x).2)
end ThinMatmul.ChainRows
