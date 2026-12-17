import RawBank
import AddressFirst

namespace ThinMatmul.RawPort
open Lean.Grind Std Addressed Transpose ScanCircuit WeightedScan WindowPower Layer GroupedRect
attribute [local instance] Semiring.natCast
universe w v
variable {K : Type w} [Lean.Grind.CommRing K]
  {S J : Type} [DecidableEq S] [DecidableEq J] {P t : Nat}
  {F : Type v} [Lean.Grind.Field F] [LE F] [DecidableLE F] {γ R : F}

def TableSupply (ok : K → Prop) (a : Unpadded.Layout J S)
    (fs : List (Step K S P)) (bs : List (Band S F)) (n : Nat)
    (c : Code K γ R t)
    (edges : ∀ f ∈ fs, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, ok e.2)
    (dec : Decoders ok c) (B M : ℕ) :=
  ∀ {U : Type} (A : Safe ok U) (X : (U → K) → Fin B → List J → K)
    (ins : ∀ i w, A.Has (fun x => X x i w)) {p : ℕ},
    State A p → (∀ i w, Read (ins i w).val p) →
    let b := A.table a fs bs n c X edges dec ins
    Built b p M × (∀ j w i, Read (b.result j w i).val (p+M))

end ThinMatmul.RawPort
