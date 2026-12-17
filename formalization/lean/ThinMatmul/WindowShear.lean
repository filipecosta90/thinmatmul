import ThinMatmul.LayerTensor
import ThinMatmul.WindowParts

/-!
# Local matrices on window parts

A label specifies all fixed digits and any other held coordinates of
a part. The dimension of a part can depend on the label. We extract
shear rows on individual parts before including them in the whole
coordinate space, so the number of labels never enters the fan-in.
-/

namespace ThinMatmul.WindowShear
open Lean.Grind ThinMatmul.SpareCopies ThinMatmul.Layer
universe u
variable {K : Type u} [CommRing K] {X : Type} {I : X → Type}
    {P h : Nat}

/-- Direct sum over the unchanged labels. -/
abbrev localIso (D : ∀ x, Iso K (I x)) : Iso K (Sigma I) := Window.onParts D

theorem power_f (D : ∀ x, Iso K (I x)) (x : X) (n : Nat) (v : Sigma I → K) :
    (fun i => ((localIso D).power n).f v ⟨x,i⟩) =
      ((D x).power n).f (fun i => v ⟨x,i⟩) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (D x).f ih

theorem power_g (D : ∀ x, Iso K (I x)) (x : X) (n : Nat) (v : Sigma I → K) :
    (fun i => ((localIso D).power n).g v ⟨x,i⟩) =
      ((D x).power n).g (fun i => v ⟨x,i⟩) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => exact ih ((localIso D).g v)

/-- One factor of a block. The label may itself include a whole
word of independent split digits. -/
structure Root (K : Type u) [CommRing K] (P : Nat) where
  X : Type
  I : X → Type
  labels : Schedule X
  rows : ∀ x, Schedule (I x)
  eq : ∀ x, DecidableEq (I x)
  fit : ∀ x, (rows x).size ≤ P
  matrix : ∀ x, Iso K (I x)

namespace Root
variable (a : Root K P)

def parts : Window.Parts a.I P := ⟨a.rows,a.fit⟩

def schedule : Schedule (Sigma a.I) := a.parts.schedule a.labels

def factor : Factor K := ⟨Sigma a.I,a.schedule,localIso a.matrix⟩

theorem size : a.factor.rows.size = a.labels.total (fun x => (a.rows x).size) := by
  simp [factor,schedule,parts,Window.Parts.schedule,Window.Parts.slots,
    Schedule.total,Schedule.size,List.length_flatMap]

theorem size_le : a.factor.rows.size ≤ a.labels.size * P := by
  rw [size]
  exact Schedule.total_le _ _ a.fit

def includePart (x : a.X) (z : Slots h (a.I x)) : Slots h a.factor.idx :=
  (z.1,⟨x,z.2⟩)

variable (h p : Nat) (r : K) (dir : Bool)

def part (x : a.X) : Layer.Axis K (Slots h (a.I x)) P :=
  letI := a.eq x
  if dir then up (a.matrix x) (a.rows x) (a.fit x) h p r
  else down (a.matrix x) (a.rows x) (a.fit x) h p r

/-- Insert the local row into the full set of slots. -/
def axis : Layer.Axis K (Slots h a.factor.idx) P where
  rows := (Schedule.fin (h+1)).pair a.schedule
  source z := (a.part h p r dir z.2.1).source (z.1,z.2.2)
  step z := ((a.part h p r dir z.2.1).step (z.1,z.2.2)).map (a.includePart z.2.1)
  main z := by rw [Row.map,(a.part h p r dir z.2.1).main]; rfl
  rising z e he := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    exact (a.part h p r dir z.2.1).rising _ i hi

theorem source (z : Slots h a.factor.idx) :
    (a.axis h p r dir).source z =
      if dir then decide (right p z.1) else decide (left p z.1) := by
  cases dir <;> rfl

theorem same_label (z : Slots h a.factor.idx) (e : Slots h a.factor.idx × K)
    (he : e ∈ ((a.axis h p r dir).step z).extra) : e.1.2.1 = z.2.1 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
  rfl

theorem axis_eval :
    applyStep (a.axis h p r dir).step =
      (if dir then upperAxis h p r else lowerAxis h p r) a.factor := by
  funext v z
  let x := z.2.1
  have localRow : applyStep (a.axis h p r dir).step v z =
      applyStep (a.part h p r dir x).step (v ∘ a.includePart x) (z.1,z.2.2) :=
    Row.eval_map _ _ _
  rw [localRow]
  letI := a.eq x
  cases dir
  · simp only [part,Bool.false_eq_true,ite_false,run_down,lowerAxis,Function.comp_apply,
      scale,lower]
    split
    · exact congrArg (fun t => r * (v z - t)) (congrFun
        (power_g a.matrix x z.1.val (slice v (prev z.1))) z.2.2).symm
    · rfl
  · simp only [part,ite_true,run_up,upperAxis,Function.comp_apply,scale,upper]
    split
    · exact congrArg (fun t => r * (v z + t)) (congrFun
        (power_f a.matrix x (z.1.val+1) (slice v (SpareCopies.next z.1))) z.2.2).symm
    · rfl

end Root
end ThinMatmul.WindowShear
