import ThinMatmul.ReaderPolicyRoomData

/-!
# A block of changing residue partitions

Each physical window groups the monomial and shared axes together
on the roots and keeps the outside coordinates as a parameter.
Identifying these coordinates with the common block array is enough
to obtain its scan. Move counts are derived from the dyadic schedule.
-/
namespace ThinMatmul.ReaderPolicy.Residues
open Lean.Grind Std WindowPower ReaderResidue BlockVariance BlockVariance.Reader
open WindowShear DyadicBlock.Dual
universe u v
variable {N b r : Nat} {K : Type u} [CommRing K]
    {A : Type v} [Field A] [LE A] [LT A] [LawfulOrderLT A]
    [IsLinearOrder A] [OrderedRing A] {S : Type} {g : S → A} {bands : List Nat}

structure Part (K : Type u) [CommRing K] (N b r : Nat) (g : S → A) (bands : List Nat) where
  hn : 2 ≤ N
  hr : 2^b ≤ N
  ps : List (Shape N)
  len : ps.length = r
  Z : Type
  z₀ : Z
  zs : Schedule Z
  nd : zs.entries.Nodup
  setup : ∀ (_ : Z) (x : Keys ps), Setup (make K b bands hn hr (shapes ps x))
  offset : Z → A
  e : Iso (Z × Physical (alphabet b bands hr).Labels ps) S
  score : ∀ z i, g (e.run (z,i)) = grade A (alphabet b bands hr) ps i + offset z

namespace Part
variable (w : Part K N b r g bands)

def base : WindowData K N w.ps.length g :=
  data K b bands w.hn w.hr w.ps w.z₀ w.zs w.nd w.setup w.offset w.e g w.score

def window : WindowData K N r g where
  X := w.base.X
  ref := w.base.ref
  classes := w.base.classes
  distinct := w.base.distinct
  readers := w.base.readers
  count x := (w.base.count x).trans w.len
  part := w.base.part
  setup := w.base.setup
  common := w.base.common
  offset := w.base.offset
  fixed := w.base.fixed

theorem actions : w.window.reset.moves = r * (perRoot b bands).length := by
  rw [WindowData.actions]
  change (moves (make K b bands w.hn w.hr (shapes w.ps (ref w.ps)))).length = _
  rw [move_count,count,w.len]

theorem duration : w.window.reset.moves = r*DyadicBlock.ticks b bands := w.actions

end Part
end ThinMatmul.ReaderPolicy.Residues

namespace ThinMatmul.ReaderPolicy.DyadicBlock.Budget
open Lean.Grind Std WindowPower BlockVariance BlockVariance.Reader
universe u v
variable {N d b k : Nat} {K : Type u} [CommRing K]
    {A : Type v} [Field A] [LE A] [LT A] [LawfulOrderLT A]
    [IsLinearOrder A] [OrderedRing A] (w : Budget K N d b k)

/-- Each list of levels is given in the increasing order used by
the numeric bounds. The corresponding window acts in reverse. -/
abbrev PhysicalPart (A : Type v) [Field A] [LE A] [LT A] [LawfulOrderLT A]
    [IsLinearOrder A] [OrderedRing A] (bands : List Nat) :=
  Residues.Part K N b w.readers.length (globalGrade A w.readers) bands.reverse

variable (parts : ∀ bs ∈ w.windows, w.PhysicalPart A bs)

/-- The clock lists batches from parent to child. Undo the last window
first, while the classes of all earlier windows are still fixed. -/
def physicalWindows : List (Reset K N w.readers.length (globalGrade A w.readers)) :=
  w.windows.attach.reverse.map fun bs => (parts bs.val bs.property).window.reset

theorem physical_durations :
    (w.physicalWindows parts).map Reset.moves = (w.durations.map (2*d * ·)).reverse := by
  rw [physicalWindows,List.map_map]
  let F := fun bs : List Nat => 2*d * duration (fun t => 4*Dyadic.visits t b) bs
  have eq : w.durations.map (2*d * ·) = w.windows.attach.map (fun bs => F bs.val) := by
    rw [List.attach_map_val,durations,List.map_map]
    rfl
  rw [eq,List.map_reverse]
  congr 1
  apply List.map_congr_left
  intro bs _
  change (parts bs.val bs.property).window.reset.moves = F bs.val
  rw [Residues.Part.duration,w.size]
  unfold F
  rw [duration_eq,ticks_reverse]

private theorem sum_scale (d : Nat) (l : List Nat) :
    (l.map (d * ·)).sum = d*l.sum := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons,List.sum_cons,ih,List.sum_cons,Nat.mul_add]

def physicalBlock : w.Block A where
  windows := w.physicalWindows parts
  count := by simp [physicalWindows,windows]
  total := by
    rw [w.physical_durations,List.sum_reverse,sum_scale,w.actions_by_duration]

end ThinMatmul.ReaderPolicy.DyadicBlock.Budget
