import WindowSelectBound
import SeedToll

/-! The work counter and the address tape are produced from the
same sweep, without rerunning the selector. The detailed recurrence
is computed before any reduction to a uniform size bound. -/
set_option autoImplicit false
set_option cleanup.letToHave false
set_option maxHeartbeats 1700000
namespace ThinMatmul.LiveCap.Inventory.Meter
open PackedBranch (Job Shapes Dots Plan Pooled Pools returned)
open PackedBranch.Parallel (Flow)
open IntegralAlgebra (K)
open Adaptive (cfg)
open Cascade.Compile (Poly)
open Computed.Storage (slots)
variable {m n d s N : ℕ} {jobs : List Job} {F G : Shapes s}
    {V : Dots} {q : Plan s jobs F G} {z : Adaptive} {x : Pools}

/-- The result traverses the cached children, preserving the preorder
of the old address tape. The second field includes tape I/O. -/
def measured (hm : 0 < m) (hn : 513 ≤ n) (z : Adaptive) (q : Plan s jobs F G)
    {x : Pools} (_ok : Pooled jobs (n^50) V x) : Slip × ℕ :=
  let r := choose hm hn z q V (n^50)
  let t : Option (Flow.Crop (K hm) s (target jobs (n^50) V) q V) :=
    (target_eq jobs (n^50) V).symm ▸ r.1
  let a : Slip := ⟨slots q,(t.map fun c => book c.f).map Tape.encode⟩
  (a,r.2+a.fee)

theorem measured_eq (hm : 0 < m) (hn : 513 ≤ n) (z : Adaptive) (q : Plan s jobs F G)
    {x : Pools} (ok : Pooled jobs (n^50) V x) :
    (measured hm hn z q ok).1 = ticket hm hn z q ok := by
  have pos : 0 < n^50 := Nat.pow_pos (by omega)
  dsimp only [measured,ticket,file]
  rw [choose_eq hm hn z q pos ok,fast_eq]

def limit (N : ℕ) := priceCap N + blockLimit N
theorem limit_poly : Poly limit := priceCap_poly.add blockLimit_poly

theorem ticket_checked (hm : 0 < m) (u : Site n d s jobs V)
    (mark : Marked (cfg n z) u.chunk q) (ok : Pooled jobs (n^50) V x)
    (room : 2^(n*d) ≤ N) :
    let r := measured hm u.hn z q ok
    r.1 = ticket hm u.hn z q ok ∧
    r.2 = quote s n jobs u.chunk + r.1.fee ∧ r.2 ≤ limit N ∧
    ∃ f : Flow (K hm) s (returned jobs (n^50) V) q u.kept,
      (choose hm u.hn z q V (n^50)).1 = some ⟨u.kept,u.fits,f⟩ ∧
      LiveChart.Realizes n d (Flow.Crop.mk u.kept u.fits f) ∧
      Bounded N (book f) ∧ r.1.code.isSome ∧ r.1.run.1 = (0,[],[],book f) := by
  have pos : 0 < n^50 := Nat.pow_pos (by have := u.hn;omega)
  have eq := measured_eq hm u.hn z q ok
  obtain ⟨b,f,hf,w⟩ := ticket_exact hm u mark ok room
  have e := choose_paid hm u mark ok room
  refine ⟨eq,congrArg (· + _) e.1,Nat.add_le_add e.2 ((congrArg Slip.fee eq).le.trans b),f,?_,?_⟩
  · rw [choose_eq hm u.hn z q pos ok,hf]
  · rw [eq];exact w

end ThinMatmul.LiveCap.Inventory.Meter
