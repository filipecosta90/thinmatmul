import ChainBook

/-! Decode tags for the three initial Fourier arrays. -/
namespace ThinMatmul.ChainRows
open IntegralAlgebra
open RootSteps (Slot load view)
open Initial (MatrixSlot visible Star)
open MultiState (Config)
open SingleRun.Spare (reserved)
open StoppedList (Input)
open GroupedRect.Combine (blocks)
open PackedFourier (apart)
open BudgetTransfer (VectorLoad)
open IntegralLayers (raw exponent cleared)
open SmoothOrders (Reserved needed lengthAt)
noncomputable section
variable {s c I J m H n d L C Q B : ℕ} {X T S : Type} {hm : 0 < m} {a b : ℕ}
  {gs : SingleRun.Lists} {p U : ℕ} {W : needed n gs → ℕ}

def query [DecidableEq X] (xs : List X) (pick : T → (Fin s → ℕ) → X)
    (i : Fin H) (z : Slot T s c) : Option (Fin H × {x // x ∈ xs}) :=
  if h : pick z.1 (view z.2) ∈ xs then some (i,⟨_,h⟩) else none

theorem query_eval [DecidableEq X] (xs : List X) (pick : T → (Fin s → ℕ) → X)
    (i : Fin H) (z : Slot T s c) (j : Fin H) (v : X → K hm) :
    (query xs pick i z).elim 0 (fun u => if j = u.1 then v u.2.1 else 0) =
      if j = i then load xs pick v z else 0 := by
  unfold query load
  split <;> simp_all

def leftRequest (G : Config (2*d)) (e : Star G ≃ Fin (Initial.stars L n d)) :
    Request (reserved n d) (Initial.xs G) (MatrixSlot L n d) :=
  fun z => ((visible n d).get z.2).bind fun u =>
    query (Initial.xs G) (Initial.pickX G) u.1 (e.symm z.1,u.2)

theorem left_fetch (R : Reserved n U (lengthAt n gs) p m W)
    (le : I ≤ reserved n d * J) (G : Config (2*d)) (e : Star G ≃ Fin (Initial.stars L n d))
    (f : Input J a b → G.X → K R.1) (i : Input I a b) :
    fetch le f (leftRequest G e) i =
      Initial.readX R G e (apart le i).1 (f (apart le i).2) := by
  funext z
  unfold fetch leftRequest Initial.readX
  cases h : (visible n d).get z.2 with
  | none => rfl
  | some u => exact query_eval _ _ _ _ _ _

theorem basis [DecidableEq S] (hm : 0 < m) (i : S) :
    (extension hm).h.map ∘ Transpose.basis i = MultiTensor.delta i := by
  funext z
  by_cases e : z = i
  · subst z
    simp only [Function.comp_apply,Transpose.basis,Transpose.put,MultiTensor.delta,
      ite_true,(extension hm).h.one]
  · simp only [Function.comp_apply,Transpose.basis,Transpose.put,MultiTensor.delta,
      ite_eq_right e,ite_eq_right (Ne.symm e),(extension hm).h.zero]

def finish (w : Limit) := wiring + (w + wiring)

open scoped Classical in
theorem vector [DecidableEq T] [DecidableEq X] {w : Limit} (le : I ≤ H * J)
    (l : Schedule (Fin H × Slot T s c)) (nd : l.entries.Nodup) (wide : c ≤ Q)
    (xs : List X) (pick : T → (Fin s → ℕ) → X)
    (f : Input J a b → X → K hm)
    (i : Ports H xs (Fin H × Slot T s c)) (j : Ports H (blocks J a b).entries (Fin H × Slot T s c))
    (ok : Realizes n d C Q B l false w i j f) :
    ∃ v : VectorLoad hm _ _ (Parallel.load le (fun z => load (C:=c) xs pick (f z))) c,
      v.slots.size = l.size ∧ v.Q = Q ∧ v.program.length ≤ (finish w).steps ∧
      exponent v.program ≤ (finish w).power ∧ ∀ t ∈ cleared v.program, EdgeBits m B t := by
  let src := entry le j
  let u : Request H xs (Fin H × Slot T s c) := fun z => query xs pick z.1 z.2
  obtain ⟨t,ht⟩ := ok.book le src u
  refine ⟨⟨_,l,nd,Q,wide,Layer.Layout.identity,t.fs,src,?_⟩,rfl,rfl,t.depth,t.power,t.bits⟩
  intro x
  rw [basis,ht]
  funext z
  exact query_eval xs pick z.1 z.2 (apart le x).1 (f (apart le x).2)

end
end ThinMatmul.ChainRows
