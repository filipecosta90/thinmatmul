import LiveSegment
import Mathlib.Data.List.Sort
/-! Recover the active state from the two first layouts of a block.
The idle roots are known only as a set. This suffices because their
first use is after the sorting in State.move. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1450000
namespace ThinMatmul.LiveChart.Clock
open PackedBranch PackedHistory RunClock
open ThinMatmul.Dyadic (Pair)
variable {s : ℕ} {jobs : List Job} {F G : Shapes s} {c : Counts}

def one : {l : List Job} → {F G : Shapes s} → Plan s l F G → List (Fin s)
  | _,_,_,.done .. => []
  | _,_,_,.fork a _ => a.active.roots
  | _,_,_,.sort a _ => a.active.roots

def two : {l : List Job} → {F G : Shapes s} → Plan s l F G → List (Fin s)
  | _,_,_,.done .. => []
  | _,_,_,@Plan.fork _ j _ _ _ tail => one (tail ⟨0,bin_pos j.batch.fit⟩)
  | _,_,_,.sort .. => []

noncomputable section
def first : {l : List Batch} → Policy (Fin s) l → List (Fin s)
  | [],_ => []
  | _::_,p => p.1.roots

def second : {l : List Batch} → Policy (Fin s) l → List (Fin s)
  | [],_ => []
  | b::_,p => first (p.2 (p.1.exchange ⟨0,bin_pos b.fit⟩))

theorem one_eq (q : Plan s jobs F G) : one q = first q.policy := by cases q <;> rfl

theorem two_eq (q : Plan s jobs F G) (stable : ClockPlan.Stable q) : two q = second q.policy := by
  cases q with
  | done => rfl
  | fork a tail =>
    rw [two, one_eq]
    exact (congrArg first (Plan.policy_fork a tail _)).symm
  | sort a tail => exact False.elim stable

theorem second_branch {b : Batch} {l : List Batch} (r : Active (Fin s) b)
    (k : Rank b → Policy (Fin s) l) :
    second (RunClock.branch r k) = first (k ⟨0,bin_pos b.fit⟩) :=
  congrArg first (RunClock.follow r k _)

theorem identify (a : Config) (p : Pair) (ps : List Pair) (w : State s c) :
    let q := a.policy (p::ps) w
    let v := w.side (a.chooseZ p)
    first q = v.y ∧ second q = v.z := by
  dsimp only [Config.policy,Config.play]
  refine ⟨rfl,?_⟩
  erw [second_branch]
  rfl
end

def complement (y z : List (Fin s)) :=
  (List.finRange s).filter (fun i => !decide (i ∈ y ++ z))

theorem free (w : State s c) : (complement w.y w.z).Perm w.x := by
  have h := w.perm.symm.filter (fun i => !decide (i ∈ w.y ++ w.z))
  rw [List.filter_append] at h
  have keep : w.x.filter (fun i => !decide (i ∈ w.y ++ w.z)) = w.x := by
    apply List.filter_eq_self.mpr
    intro i hi
    obtain ⟨a,b⟩ := (w.disjoint.2.2.2 i).2.1 hi
    simp [a,b]
  have drop : (w.y ++ w.z).filter (fun i => !decide (i ∈ w.y ++ w.z)) = [] :=
    List.filter_eq_nil_iff.mpr (fun i hi => by simp [hi])
  rw [keep,drop,List.append_nil] at h
  exact h

theorem ordered {x y : List (Fin s)} (h : x.Perm y) :
    x.mergeSort (fun i j => decide (i ≤ j)) = y.mergeSort (fun i j => decide (i ≤ j)) :=
  ((List.mergeSort_perm _ _).trans (h.trans (List.mergeSort_perm _ _).symm)).eq_of_pairwise'
    (List.pairwise_mergeSort' (· ≤ ·) _) (List.pairwise_mergeSort' (· ≤ ·) _)

theorem moved (w v : State s c) (ey : v.y = w.y) (ez : v.z = w.z)
    (f : Rule) (i : Rank (f.Y c)) (j : Rank (f.Z c)) :
    v.move f i j = w.move f i j := by
  have ex : v.x.Perm w.x := (free v).symm.trans (by rw [ey,ez]; exact free w)
  have y : v.left f = w.left f := by
    cases w; cases v; simp only [State.left] at *; congr
  have z : v.right f = w.right f := by
    cases w; cases v; simp only [State.right] at *; congr
  simp only [State.move, y,z, ordered (ex.append_right _)]

theorem same (a : Config) (p : Pair) (ps : List Pair) (w v : State s c)
    (ey : v.y = w.y) (ez : v.z = w.z) :
    a.policy (p::ps) v = a.policy (p::ps) w := by
  have ey' : (v.side (a.chooseZ p)).y = (w.side (a.chooseZ p)).y := by
    cases a.chooseZ p <;> first | exact ey | exact ez
  have ez' : (v.side (a.chooseZ p)).z = (w.side (a.chooseZ p)).z := by
    cases a.chooseZ p <;> first | exact ey | exact ez
  generalize h₁ : v.side (a.chooseZ p) = b at ey' ez'
  generalize h₂ : w.side (a.chooseZ p) = d at ey' ez'
  have y : b.left (a.rule p false) = d.left (a.rule p false) := by
    cases b; cases d; simp only [State.left] at *; congr
  have z : b.right (a.rule p false) = d.right (a.rule p false) := by
    cases b; cases d; simp only [State.right] at *; congr
  simp only [Config.policy,Config.play,h₁,h₂,y,z,moved d b ey' ez']
  rfl

end ThinMatmul.LiveChart.Clock
