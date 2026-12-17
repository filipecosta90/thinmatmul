import ThinMatmul.WindowShearLabels

/-!
# Simultaneous execution on disjoint parts

At slot s take the row for its own label. If every row stays at
that label then, on that part, execution agrees with the complete
program selected by the label. Programs can use arbitrary coefficients
and different supports.
-/
namespace ThinMatmul.WindowShear
open Lean.Grind ThinMatmul.Layer
universe u
variable {K : Type u} [CommRing K] {S X : Type} {P : Nat}
    (key : S → X)

def Agree (x : X) (v w : S → K) : Prop := ∀ s, key s = x → v s = w s

variable {key}

theorem Fixed.agree {f : Step K S P} (fixed : Fixed key f)
    {x : X} {v w : S → K} (ok : Agree key x v w) :
    Agree key x (applyStep f v) (applyStep f w) := by
  intro s hs
  have e : (f s).extra.map (Row.read v) = (f s).extra.map (Row.read w) := by
    apply List.map_congr_left
    intro i hi
    exact congrArg (i.2 * ·) (ok _ (((fixed s).2 i hi).trans hs))
  simp only [applyStep,Row.eval,GradedExpansion.Plan.sumOn,e]
  exact congrArg (· + _) (congrArg ((f s).main.2 * ·) (ok _ ((fixed s).1.trans hs)))

variable (key)

def route : Nat → (X → List (Step K S P)) → List (Step K S P)
  | 0, _ => []
  | n+1, fs => (fun z => ((fs (key z)).headD (fun s => Row.single s 1)) z) ::
      route n (fun x => (fs x).tail)

variable (n : Nat) (fs : X → List (Step K S P))

theorem route_length : (route key n fs).length = n := by
  induction n generalizing fs with
  | zero => rfl
  | succ n ih => rw [route,List.length_cons,ih]

theorem route_row (size : ∀ x, (fs x).length = n)
    (g : Step K S P) (hg : g ∈ route key n fs) (z : S) :
    ∃ f ∈ fs (key z), g z = f z := by
  induction n generalizing fs with
  | zero => cases hg
  | succ n ih =>
    rw [route,List.mem_cons] at hg
    rcases hg with rfl|hg
    · dsimp only
      have e := size (key z)
      cases eq : fs (key z) with
      | nil => simp [eq] at e
      | cons a l => exact ⟨a,List.mem_cons_self,rfl⟩
    · obtain ⟨f,hf,eq⟩ := ih (fun x => (fs x).tail) (by simp [size]) hg
      exact ⟨f,List.mem_of_mem_tail hf,eq⟩

theorem route_fixed (size : ∀ x, (fs x).length = n)
    (fixed : ∀ x, ∀ f ∈ fs x, Fixed key f) (g : Step K S P) (hg : g ∈ route key n fs) :
    Fixed key g := by
  intro z
  obtain ⟨f,hf,eq⟩ := route_row key n fs size g hg z
  rw [eq]
  exact fixed _ f hf z

theorem route_eval (size : ∀ x, (fs x).length = n)
    (fixed : ∀ x, ∀ f ∈ fs x, Fixed key f)
    (x : X) {v w : S → K} (ok : Agree key x v w) :
    Agree key x (Layer.run (route key n fs) v) (Layer.run (fs x) w) := by
  induction n generalizing fs v w with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero (size x)]
    exact ok
  | succ n ih =>
    let g : Step K S P := fun z => ((fs (key z)).headD (fun s => Row.single s 1)) z
    let tails := fun y => (fs y).tail
    have len : ∀ y, (tails y).length = n := by simp [tails,size]
    have held : ∀ y, ∀ f ∈ tails y, Fixed key f :=
      fun y f hf => fixed y f (List.mem_of_mem_tail hf)
    have e := size x
    cases eq : fs x with
    | nil => simp [eq] at e
    | cons a l =>
      have same := (fixed x a (by simp [eq])).agree ok
      have next : Agree key x (applyStep g v) (applyStep a w) := by
        intro s hs
        have row : g s = a s := by simp [g,hs,eq]
        unfold applyStep
        rw [row]
        exact same s hs
      have t := ih tails len held next
      rw [show tails x = l by simp [tails,eq]] at t
      exact t

end ThinMatmul.WindowShear
