import LiveFast
import LiveFinish

namespace ThinMatmul.LiveCap.Inventory
open PackedBranch (Job Shapes Dots Plan Pooled returned Pools)
open PackedBranch.Parallel (Flow)
open IntegralAlgebra (K)
open IntegralAlgebra.VectorBranch
open Adaptive (cfg)
variable {m n d s H N : ℕ} {hm : 0 < m} {jobs : List Job} {F G : Shapes s}
    {V W : Dots} {q : Plan s jobs F G} {z : Adaptive}

open LiveChart
theorem compiled_site (hm : 0 < m) (u : Site n d s jobs V)
    (mark : Marked (cfg n z) u.chunk q) {x : Pools} (pos : 0 < n^50)
    (ok : Pooled jobs (n^50) V x) (room : 2^(n*d) ≤ N) :
    ∃ f : Flow (K hm) s (returned jobs (n^50) V) q u.kept,
      fast hm u.hn z q pos ok = some ⟨u.kept,u.fits,f⟩ ∧
      Realizes n d (Flow.Crop.mk u.kept u.fits f) ∧
      Bounded N (book f) ∧
      ∃ tape, file hm u.hn z q pos ok = some tape ∧
        (Tape.run tape (0,[],[],[])).1 = (0,[],[],book f) ∧
        (Tape.run tape (0,[],[],[])).2 ≤ Tape.budget N := by
  have h := exact_payload Front.crossing hm u mark pos ok room
  simp only [fast_eq, file_eq]
  exact h

end ThinMatmul.LiveCap.Inventory
