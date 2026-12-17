import SeedModel
import ChainActiveRows

/-! Retained resident rows. Their matrix entries are projections of the
full branch rather than a separate oracle in the stored data. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 4500
namespace ThinMatmul.ChainRows.Prefix.Machine.Space
open IntegralAlgebra
open PackedBranch (Group Plan Shapes Job Dots Pooled Pools config returned)
open VectorBranch (On)
open PackedHistory (History Batch)
variable {m n D t H I : ℕ} {hm : 0 < m} {X Y T : Type}
  {xs : List X} {ys : List Y} {l : List Batch} {F : History l → Y → X → K hm}
  {jobs : List Job} {U V : Shapes t} {x : Pools} {d : Dots}

def slice [DecidableEq T] (ts : List T) (e : On ts ↪ On xs)
    (F : History l → Y → X → K hm) (w : History l) (y : Y) (z : T) : K hm :=
  if h : z ∈ ts then F w y (e ⟨z,h⟩).1 else 0

theorem slice_eq [DecidableEq T] {ts : List T} (e : On ts ↪ On xs)
    (F : History l → Y → X → K hm) (w : History l) (y : Y) (z : On ts) :
    slice ts e F w y z.1 = F w y (e z).1 := dite_eq_left z.2

structure Trimmed (n D : ℕ) (xs : List X) (ys : List Y) (F : History l → Y → X → K hm) where
  T : Type
  [eq : DecidableEq T]
  ts : List T
  e : On ts ↪ On xs
  proof : Recipe n D ts ys (slice ts e F)
  zero : ∀ w (y : On ys) (x : On xs), (∀ z, e z ≠ x) → F w y.val x.val = 0

attribute [instance] Trimmed.eq

theorem Trimmed.retain (t : Trimmed n D xs ys F) : Retained n D xs ys F :=
  ⟨_,t.ts,t.e,_,t.proof.model,fun w y z => slice_eq t.e F w y.1 z,t.zero⟩

abbrev TrimmedBlock (n D : ℕ) (reader : Group.Reader (K hm)) (I : ℕ) (pos : 0 < H)
    (q : Plan t jobs U V) (ok : Pooled jobs H d x) :=
  Trimmed n D ((config I d U).tensor (K hm)).xs
    ((config I (returned jobs H d) V).tensor (K hm)).xs
    (fun w => ((reader.block q I pos ok).run w).maps.left)
end ThinMatmul.ChainRows.Prefix.Machine.Space
