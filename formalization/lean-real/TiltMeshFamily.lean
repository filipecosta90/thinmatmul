import TiltMeshTake

set_option autoImplicit false
set_option cleanup.letToHave false
set_option maxHeartbeats 1250000
set_option maxRecDepth 4900
namespace ThinMatmul.IntegralAlgebra.Recover
open VectorBranch
open MultiTensor (Tensor Restriction delta)
open PackedHistory (Batch Rank Active History)
open PackedRestriction (Siblings Node Tree)
open PackedBranch
attribute [local instance high] wired
variable {m P B I Q V D s t d a b c r p n u v : ℕ} {hm : 0 < m}
    {w : Batch} {R : Type} [DecidableEq R]

open scoped Classical
namespace Direct
def canonical (A : Active R w) (size : (p+1)*r = b+c+a)
    (v : Rank w → Interpolate.Labels w.s) (room : Q*(p+1)^w.s ≤ V)
    (fit : D ≤ Q*(p+2)^(w.s-w.k)) (I : ℕ) (π : Rank w → Fin w.s → Fin w.s)
    (ok : ∀ h, Interpolate.Reorders (π h) ∧ A.labels h = v h ∘ π h)
    (small : (p+3)*(p+1) ≤ P) (height : 2*(p+1) ≤ 2^B) :
    Family P B w.s (canonicalAt (BinarySplit.laws (K hm) size) A v room fit I π ok) := by
  letI : DecidableEq (BatchCanonical.roots (K hm) I V w.s a b r).X := inferInstanceAs (DecidableEq (BatchCanonical.Held I w.s))
  letI : DecidableEq (BatchCanonical.roots (K hm) I V w.s a b r).Y := inferInstanceAs (DecidableEq (BatchCanonical.Reader I V w.s))
  letI : DecidableEq (BatchCanonical.roots (K hm) I V w.s a b r).Z := inferInstanceAs (DecidableEq (BatchCanonical.Reader I V w.s))
  apply Family.post
  · apply Family.prepend
    · exact (sparse A size small height).keep _
    · exact Routing.borrow _ _ _ _ _
    · exact MultiTensor.Tensor.Distinct.prod (A:=PackedBranch.source _ _ _ _ _ _) ⟨Panel.indices_nodup _ (List.nodup_finRange _) _, Panel.indices_nodup _ (BatchRestriction.cells_nd ..) _, Panel.indices_nodup _ (BatchRestriction.cells_nd ..) _⟩ (reserve_nd _ _)
  · exact fun h => Routing.refund I a b c (ok h).1 (ok h).2 _
  · exact fun _ => (branch_distinct ..).prod (reserve_nd I Q)

def configurations (A : Active R w) (size : (p+1)*r = b+c+a)
    (v : Rank w → Interpolate.Labels w.s) (room : Q*(p+1)^w.s ≤ V)
    (fit : D ≤ Q*(p+2)^(w.s-w.k)) (I U W : ℕ) (δ : MultiState.Split s w.s t)
    (rest : Shapes t) (π : Rank w → Fin w.s → Fin w.s)
    (ok : ∀ h, Interpolate.Reorders (π h) ∧ A.labels h = v h ∘ π h)
    (small : (p+3)*(p+1) ≤ P) (height : 2*(p+1) ≤ 2^B) :
    Family P B w.s
      (configurationsAt (BinarySplit.laws (K hm) size) A v room fit I U W δ rest π ok) := by
  let G := δ.config I U V W (MultiState.parent w.s a b r) rest
  letI := dx (hm:=hm) G
  letI := dy (hm:=hm) G
  letI := dz (hm:=hm) G
  apply Family.post
  · apply Family.prepend
    · exact (canonical A size v room fit I π ok small height).keep _
    · exact Routing.isolate .. 
    · exact MultiState.separated_nd (K:=K hm) I U V W (MultiState.parent w.s a b r) rest
  · exact fun h => Routing.restore ..
  · exact fun h => MultiState.separated_nd (K:=K hm) I U D W (MultiState.child a b c (v h)) rest


end Direct
end ThinMatmul.IntegralAlgebra.Recover
