import StraightSourceDebitScan

/-! Join every test and all time slices on the original alphabet. -/
set_option autoImplicit false
set_option maxHeartbeats 270000
set_option maxRecDepth 4000
namespace ThinMatmul.SourceDebit
open Addressed Lean.Grind Std Transpose ScanCircuit WeightedScan WindowPower Layer GroupedRect
open BoundedBank (Allowed prefix_allowed)
universe w v u
variable {K : Type w} [CommRing K] {ok : K → Prop} {U S J : Type} (A : Safe ok U)
  [DecidableEq S] [DecidableEq J] {P B t : Nat}
  {F : Type v} [Field F] [LE F] [DecidableLE F] {γ R : F}
  (a : Unpadded.Layout J S) (fs : List (Step K S P)) (bs : List (Band S F)) (n : Nat)
  (c : Code K γ R t) (X : (U → K) → Fin B → List J → K)

theorem unpack_build {V : Safe ok U} {W : Nat} {P : Safe ok U → Type}
    {motive : V.Builds W P → Sort u} (t : V.Builds W P)
    (f : ∀ dest cost saves result, motive ⟨dest,cost,saves,result⟩) :
    Safe.Builds.casesOn (motive:=motive) t f = f t.dest t.cost t.saves t.result := by
  cases t
  rfl

theorem table
    (edges : ∀ f ∈ fs, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, ok e.2)
    (dec : Decoders ok c) (ins : ∀ i w, A.Has (fun x => X x i w))
    (start : ready A) (small : ∀ good, compact (dec good).val) :
    ready (A.table a fs bs n c X edges dec ins).dest := by
  unfold Safe.table
  simp (config := {iota := false, proj := false}) only [unpack_build]
  apply many _ _ _ _ _ start
  intro i hi V av rv
  apply many _ _ _ _ _ rv
  intro j hj H vh rh
  exact cutoff H (Unpadded.prefixNet a (fs.take j)) ((bs.get i).z n) c
    (prefix_allowed a fs ok edges j) dec small X (fun i w => vh _ (av _ (ins i w)))
    rh (prefix_compact _ _)

end ThinMatmul.SourceDebit
