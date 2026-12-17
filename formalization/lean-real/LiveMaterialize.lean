import LiveUsed
import LivePageBits

/-! Exact selected maps and the serialized dot addresses refer to
one and the same branch tree. No predicate about reader programs is
tested during export. -/
namespace ThinMatmul.LiveCap.Inventory
open PackedBranch (Job Shapes Dots Plan Pooled returned Pools)
open PackedBranch.Parallel (Flow)
open IntegralAlgebra (K)
open IntegralAlgebra.VectorBranch
open Adaptive (cfg)
variable {m n d s H N : ℕ} {hm : 0 < m} {jobs : List Job} {F G : Shapes s}
    {V W : Dots} {q : Plan s jobs F G} {z : Adaptive}

def payload (hm : 0 < m) (hn : 513 ≤ n) (z : Adaptive)
    (q : Plan s jobs F G) {x : Pools} (pos : 0 < H) (ok : Pooled jobs H V x) :=
  (generate hm hn z q pos ok).map Tape.encode

open LiveChart
theorem exact_payload (cross : Front.Crossing) (hm : 0 < m) (u : Site n d s jobs V)
    (mark : Marked (cfg n z) u.chunk q) {x : Pools} (pos : 0 < n^50)
    (ok : Pooled jobs (n^50) V x) (room : 2^(n*d) ≤ N) :
    ∃ f : Flow (K hm) s (returned jobs (n^50) V) q u.kept,
      select hm u.hn z q pos ok = some ⟨u.kept,u.fits,f⟩ ∧
      Realizes n d (Flow.Crop.mk u.kept u.fits f) ∧
      Bounded N (book f) ∧
      ∃ tape, payload hm u.hn z q pos ok = some tape ∧
        (Tape.run tape (0,[],[],[])).1 = (0,[],[],book f) ∧
        (Tape.run tape (0,[],[],[])).2 ≤ Tape.budget N := by
  obtain ⟨o,B,auth⟩ := original mark
  obtain ⟨lo,hi,size,_,time⟩ := heights mark o
  let f := (Front.begin hm mark B auth size).flow
  have picked := Front.begin_chosen hm mark B auth size pos ok
  have real := realizes_of_coincides o f (Front.begin_ready hm mark B auth size)
    (fun _ hI => Front.comparison hm mark B auth size cross hI time)
  have bound := bounded_book u mark room f
  exact ⟨f,picked,real,bound,Tape.encode (book f),
    by rw [payload,generate_eq,picked];rfl,Tape.unpack _,Tape.bounded bound⟩

end ThinMatmul.LiveCap.Inventory
