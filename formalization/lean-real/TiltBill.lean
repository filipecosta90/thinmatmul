import ZeroTiltPool
import TiltRates

/-! Read counts of the side held by a batch. Summing the costs for
the two long sides recovers the exact KL charge on X. -/

set_option autoImplicit false

namespace ThinMatmul.ZeroTilt
open PackedHistory (Batch)
open SingleRun (Trace mesh)
open ThinMatmul.Dyadic (Pair frac level)
open Population (ell r)
noncomputable section

variable {s n M : ℕ}

def tagAxis (j : Fin 3) (l : List Batch) :=
  l.map fun b => { b with held := if b.held = j then 1 else 0 }

def forAxis (T : Trace s n M) (j : Fin 3) : PackedPool.Plan :=
  fun q i => tagAxis j (T.plan q i)

def tiltBill (T : Trace s n M) (j : Fin 3) (bands : List ℕ) :=
  SharpGains.total (M/(n:ℝ)) (forAxis T j) (pairs n bands)

end
end ThinMatmul.ZeroTilt
