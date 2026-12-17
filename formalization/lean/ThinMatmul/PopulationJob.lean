import ThinMatmul.PopulationEntropy

/-!
The numerical data of a four-label batch. The same counts determine the
prototype, the number of digits, the copy update and the dot update.
For each pair of moves the first family and its mirror give identical
lists on XY and XZ. The last batch is performed twice on YZ.
-/
namespace ThinMatmul.Population
open ThinMatmul.Dyadic Interpolate BatchCanonical

def prototype (s : Nat) (c : Counts) : Labels s :=
  let l : Letters := List.replicate (c.first s) 0 ++ List.replicate c.middle 1 ++
    List.replicate c.middle 2 ++ List.replicate c.exchange 3
  fun i => l[i.val]?.getD 0

theorem prototype_spec {s : Nat} {c : Counts} (h : c.Fits s) :
    Represents (prototype s c) c := by
  let l : Letters := List.replicate (c.first s) 0 ++ List.replicate c.middle 1 ++
    List.replicate c.middle 2 ++ List.replicate c.exchange 3
  have len : l.length = s := by simpa [l,Nat.add_assoc] using counts_sum h
  have e : List.ofFn (prototype s c) = l := by
    apply List.ext_getElem
    · simp [len]
    · intro i hi hj
      rw [List.getElem_ofFn]
      change l[i]?.getD 0 = _
      rw [List.getElem?_eq_getElem hj]
      rfl
  constructor <;> simp [e,l,List.count_replicate]

structure Job where
  move : Pair
  early : Bool
  size : Nat
  reads : Bool
  deriving DecidableEq, Repr

def Job.p (J : Job) := mult J.move J.early - 1
def Job.word (J : Job) : Labels J.size := prototype J.size (counts J.move J.early J.size)
def Job.digits (J : Job) (n : Nat) := Interpolate.digits J.word n
def Job.copies (J : Job) (n k I : Nat) :=
  nextCopies I (J.digits n) (2^n) (outputLength n k J.reads)
def Job.dots (J : Job) (n k V : Nat) :=
  nextDot V J.p (J.digits n) (outputLength n k J.reads) J.word
def Job.copyNeed (J : Job) (n k : Nat) :=
  T (J.digits n) (2^n) (outputLength n k J.reads) *
    (2^n + outputLength n k J.reads - 1)^(J.digits n)
def Job.dotNeed (J : Job) := (J.p + 1)^J.size

theorem Job.word_spec {J : Job} (h : J.move.Valid) :
    Represents J.word (counts J.move J.early J.size) := prototype_spec (count_fits h _ _)

theorem Job.p_spec {J : Job} (h : J.move.Valid) : 0 < J.p ∧ J.p+1 = mult J.move J.early := by
  have := (mult_range h J.early).1
  unfold Job.p
  omega

def Turn.firstY (a : Turn) : Job := ⟨a.step,true,a.v.y,true⟩
def Turn.firstZ (a : Turn) : Job := ⟨a.step,true,a.v.z,true⟩
def Turn.secondX (a : Turn) : Job := ⟨a.step,false,a.middle.x,true⟩
def Turn.secondOther (a : Turn) : Job := ⟨a.step,false,a.earners,false⟩

def Turn.side (a : Turn) : List Job := [a.secondX,a.firstZ,a.firstY]
def Turn.width (a : Turn) : List Job := [a.secondOther,a.secondOther]
def Turn.all (a : Turn) : List Job :=
  a.width ++ [a.secondX,a.secondX,a.firstZ,a.firstZ,a.firstY,a.firstY]

theorem Turn.mirrored (a : Turn) :
    a.flip.firstY = a.firstZ ∧ a.flip.firstZ = a.firstY ∧
    a.flip.secondX = a.secondX ∧ a.flip.secondOther = a.secondOther := by
  obtain ⟨hm,_,he⟩ := turn_flip a
  refine ⟨rfl,rfl,?_,?_⟩
  · rw [Turn.secondX,hm]; rfl
  · rw [Turn.secondOther,he]; rfl

theorem Turn.sizes {a : Turn} (ok : a.step.Valid) (J : Job) (h : J ∈ a.all) :
    J.move = a.step ∧ J.size ≤ a.v.total := by
  have hm : a.middle.total = a.v.total := (middle_counts ok.1 a.v).1
  have hx : a.middle.x ≤ a.v.total := by rw [← hm]; unfold Pop.total; omega
  have hz : a.earners ≤ a.v.total := by
    rw [← hm]
    unfold Turn.earners active Pop.total Pop.outside
    split <;> omega
  have hy : a.v.y ≤ a.v.total := by unfold Pop.total Pop.outside; omega
  have hw : a.v.z ≤ a.v.total := by unfold Pop.total Pop.outside; omega
  simp only [Turn.all,Turn.width,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,
    or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨rfl,by assumption⟩

end ThinMatmul.Population
