import RamWireImage

/-! Replace every grouped component in a script by its raw bit
streams and recover precisely the circuit used by the packed backend.
The static shape indices and the direct vector base are unchanged. -/
namespace ThinMatmul.WordRAM.Flat
open Straight
variable {I x y k r e u v a b c d N M : ℕ}

namespace Physical

inductive File : ℕ → ℕ → ℕ → ℕ → Type where
  | base (a b : ℕ) : File a b 1 0
  | frame {a b c d N M I x y k r e u v : ℕ} (prev : File a b c d)
    (m : Physical.Image I x y k r e u v)
    (hi : 0<I) (hx : 0<x) (hk : 0<k) (hu : 0<u) (hv : 0<v)
    (rows : N≤a*x*u) (inner : M≤b*y*v) : File N M (c*k) (d+1)

set_option exponentiation.threshold 262144
def rebuild (p : Named a b c) (m : Physical.Image I x y k r e u v)
    (hi : 0<I) (hx : 0<x) (hk : 0<k) (hu : 0<u) (hv : 0<v)
    (rows : N≤a*x*u) (inner : M≤b*y*v) : Named N M (c*k) :=
  letI := p.eq
  if hp : 0 < p.P.products then
    let w := span_spec hu hv
    ⟨(load m).compile p.P hx hk hp hi hu hv rows inner,
      inferInstanceAs (DecidableEq (Fin _ × (panelCode w.2.1 w.2.2.1 w.1).W))⟩
  else (.direct N M (c*k) : Design N M (c*k)).run

theorem rebuild_eq (p : Named a b c) (L : Frame I x y k r e u v)
    (hi : 0<I) (hx : 0<x) (hk : 0<k) (hu : 0<u) (hv : 0<v)
    (rows : N≤a*x*u) (inner : M≤b*y*v) :
    rebuild p L.image hi hx hk hu hv rows inner =
      applyFrame p L hi hx hk hu hv rows inner := by
  unfold rebuild applyFrame
  split
  · rename_i hp
    let _ := p.eq
    exact same (L.compile_bits p.P hx hk hp hi hu hv rows inner)
  · rfl

def File.run : {a b c d : ℕ} → File a b c d → Named a b c
  | _,_,_,_, .base a b => ⟨Bilinear.directCode a b 1,inferInstance⟩
  | _,_,_,_, .frame prev m hi hx hk hu hv rows inner =>
    rebuild prev.run m hi hx hk hu hv rows inner

end Physical

namespace Archive

def file : {a b c d : ℕ} → Archive a b c d → Physical.File a b c d
  | _,_,_,_, .start a b => .base a b
  | _,_,_,_, .step prev L hi hx hk hu hv rows inner =>
    .frame prev.file L.image hi hx hk hu hv rows inner

theorem file_run (v : Archive a b c d) : v.file.run = replay v := by
  induction v with
  | start => rfl
  | step _ _ _ _ _ _ _ _ _ ih =>
    rw [file,Physical.File.run,ih,Physical.rebuild_eq,replay]

theorem bit_program (s : Script a b c d) :
    let v := extract s
    v.file.run = v.visit.1 ∧
    Tape.read v.file.run.tape = some (machine s.emit.P) ∧
    v.physicalSetup + v.visit.2*v.physicalProbe ≤
      d*(2^46*(v.size+1)^3)+(d+1)*requests d v.size*(2^30*(v.size+1)^2) := by
  intro v
  rw [file_run,visit_eq]
  exact ⟨rfl,archived s,physical_total s⟩

end Archive

namespace Data

def diskLast (v : Data a b c) : Named a c b :=
  let p := v.records.file.run
  ⟨p.P.cropCode le_rfl le_rfl v.room,p.eq⟩

def diskInner (v : Data a b c) : Named a b c :=
  let p := v.diskLast
  letI := p.eq
  ⟨p.P.reorient,p.eq⟩

theorem diskLast_eq (v : Data a b c) : v.diskLast = v.cachedLast := by
  rw [cachedLast_eq]
  unfold diskLast last
  rw [Archive.file_run]

theorem diskInner_eq (v : Data a b c) : v.diskInner = v.cachedInner := by
  unfold diskInner cachedInner
  rw [diskLast_eq]

end Data
end ThinMatmul.WordRAM.Flat
