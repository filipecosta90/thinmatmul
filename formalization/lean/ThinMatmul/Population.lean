import ThinMatmul.PopulationCounts

/-!
Integer population dynamics of the two mirrored families in D.
The current numbers of X, Y and Z outputs determine every move. A
tie goes to Y in the first family and to Z in the mirrored family.
-/
namespace ThinMatmul.Population
open ThinMatmul.Dyadic
structure Pop where
  x : Nat
  y : Nat
  z : Nat
  deriving DecidableEq, Repr

def Pop.flip (v : Pop) : Pop := ⟨v.x,v.z,v.y⟩
def Pop.outside (v : Pop) := v.y+v.z
def Pop.total (v : Pop) := v.x+v.outside

def mid (u : Nat) (v : Pop) : Pop :=
  let y := (first u v.y).exchange
  let z := (first u v.z).exchange
  ⟨v.x+y+z,v.y-y,v.z-z⟩

/-- Number of non-X outputs not on the chosen leg just before
the second move. This is the size of the batch earning width. -/
def active (w : Pop) (chooseY : Bool) := if chooseY then w.z else w.y

def finish (u : Nat) (w : Pop) (chooseY : Bool) : Pop :=
  let x := (second u w.x).exchange
  let b := (second u (active w chooseY)).exchange
  if chooseY then ⟨w.x-x,w.y+x+b,w.z-b⟩ else ⟨w.x-x,w.y-b,w.z+x+b⟩

structure Turn where
  step : Pair
  v : Pop
  chooseY : Bool
  deriving DecidableEq, Repr

def Turn.flip (a : Turn) : Turn := ⟨a.step,a.v.flip,!a.chooseY⟩
def Turn.middle (a : Turn) := mid a.step.u a.v
def Turn.next (a : Turn) := finish a.step.u a.middle a.chooseY
def Turn.earners (a : Turn) := active a.middle a.chooseY

def choose (v : Pop) (p : Pair) : Turn :=
  let w := mid p.u v
  ⟨p,v,decide (w.y ≤ w.z)⟩

variable {p : Pair} {a : Turn} {u : Nat}

theorem turn_flip (a : Turn) :
    a.flip.middle = a.middle.flip ∧ a.flip.next = a.next.flip ∧ a.flip.earners = a.earners := by
  have m : a.flip.middle = a.middle.flip := by
    simp only [Turn.flip,Turn.middle,mid,Pop.flip]
    congr 1
    omega
  refine ⟨m,?_,?_⟩
  · rw [Turn.next,Turn.next,m]
    cases h : a.chooseY <;> simp [Turn.flip,h,finish,active,Pop.flip]
  · rw [Turn.earners,Turn.earners,m]
    cases h : a.chooseY <;> simp [Turn.flip,h,active,Pop.flip]

theorem chosen (v : Pop) (p : Pair) :
    (choose v p).middle.outside ≤ 2*(choose v p).earners := by
  simp only [choose,Turn.middle,Pop.outside,Turn.earners,active,decide_eq_true_eq]
  split <;> omega

theorem middle_counts (hu : 2 ≤ u) (v : Pop) :
    (mid u v).total = v.total ∧
    (mid u v).outside + (first u v.y).exchange + (first u v.z).exchange = v.outside := by
  have h₁ := first_fits hu v.y
  have h₂ := first_fits hu v.z
  unfold Counts.Fits at *
  simp only [mid,Pop.total,Pop.outside]
  omega

theorem finish_counts (hu : 2 ≤ u) (w : Pop) (b : Bool) :
    (finish u w b).total = w.total ∧
    (finish u w b).outside = w.outside + (second u w.x).exchange := by
  have hx := second_fits hu w.x
  have hy := second_fits hu w.y
  have hz := second_fits hu w.z
  unfold Counts.Fits at *
  cases b <;> simp only [finish,active,Pop.total,Pop.outside,Bool.false_eq_true,ite_true,ite_false] <;>
    omega

theorem turn_total (h : a.step.Valid) : a.next.total = a.v.total :=
  (finish_counts h.1 a.middle a.chooseY).1.trans (middle_counts h.1 a.v).1

def initial (d : Nat) : Pop := ⟨d,0,0⟩

/-- Process steps from largest L to smallest, the reverse of list order. -/
def finalPop (d : Nat) : List Pair → Pop
  | [] => initial d
  | p::l => (choose (finalPop d l) p).next

def turns (d : Nat) : List Pair → List Turn
  | [] => []
  | p::l => choose (finalPop d l) p :: turns d l

inductive Run : Pop → List Turn → Pop → Prop
  | nil (v : Pop) : Run v [] v
  | cons {v : Pop} {l : List Turn} {a : Turn} (prev : Run v l a.v)
      (ok : a.step.Valid) (fewer : a.middle.outside ≤ 2*a.earners) :
      Run v (a::l) a.next

theorem Run.total {v w : Pop} {l : List Turn} (h : Run v l w) : w.total = v.total := by
  induction h with
  | nil => rfl
  | cons _ ok _ ih => exact (turn_total ok).trans ih

theorem Run.mirror {v w : Pop} {l : List Turn} (h : Run v l w) :
    Run v.flip (l.map Turn.flip) w.flip := by
  induction h with
  | nil => exact .nil _
  | @cons l a _ ok fewer ih =>
    obtain ⟨hm,hn,he⟩ := turn_flip a
    rw [List.map_cons,← hn]
    refine .cons ih ok ?_
    rw [hm,he]
    simpa [Pop.outside,Pop.flip,Nat.add_comm] using fewer

theorem generated (d : Nat) {l : List Pair} {a b : Nat} (h : Path l a b) :
    Run (initial d) (turns d l) (finalPop d l) ∧ (turns d l).map Turn.step = l := by
  induction h with
  | nil => exact ⟨.nil _,rfl⟩
  | cons ok _ ih =>
    exact ⟨.cons ih.1 ok (chosen _ _),by rw [turns,List.map_cons,ih.2];rfl⟩

end ThinMatmul.Population
