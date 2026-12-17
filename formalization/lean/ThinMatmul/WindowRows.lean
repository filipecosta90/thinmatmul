import ThinMatmul.LayerShear
import ThinMatmul.PanelBasics

/-!
# Sparse rows for a window in Appendix G

For a linear map each output can have a different list of relevant
input slots. Lists may repeat entries. The resulting Layer.Step
has one identity edge and at most the listed number of other edges.
-/
namespace ThinMatmul.Window
open Lean.Grind ThinMatmul.Layer ThinMatmul.SpareCopies
open ThinMatmul.Panel (total total_cons total_nil total_delta uniq uniq_nodup uniq_length mem_uniq)
universe u
variable {K : Type u} [CommRing K] {S : Type} {P : Nat}

def Local (f : Op K S) (s : S) (l : List S) : Prop :=
  ∀ x y : S → K, (∀ i ∈ l, x i = y i) → f x s = f y s

theorem sum_linear (f : Op K S) (hf : Linear f) (s : S) (l : List S) (g : S → S → K) :
    total l (fun i => f (g i) s) = f (fun j => total l (fun i => g i j)) s := by
  induction l with
  | nil => simp only [total_nil,hf.zero]
  | cons a l ih =>
    simp only [total_cons,ih]
    exact (congrFun (hf.add (g a) (fun j => total l (fun i => g i j))) s).symm

variable [DecidableEq S]

theorem row_sum (f : Op K S) (hf : Linear f) (s : S) (l : List S)
    (h : Local f s l) (x : Vec K S) :
    total (uniq l) (fun i => f (delta i) s * x i) = f x s := by
  let terms := fun i => scale (x i) (delta i)
  have h₁ : ∀ j ∈ l, total (uniq l) (fun i => terms i j) = x j := by
    intro j hj
    have sub : (fun i => terms i j) = (fun i => if j = i then x j else 0) := by
      funext i
      by_cases a : j = i
      · subst i; simp [terms,scale,delta,Semiring.mul_one]
      · simp [terms,scale,delta,a,Semiring.mul_zero]
    rw [sub,total_delta _ (uniq_nodup _),ite_eq_left ((mem_uniq _ _).mpr hj)]
  refine Eq.trans ?_ ((sum_linear f hf s (uniq l) terms).trans (h _ _ h₁))
  apply Panel.total_congr
  intro i _
  unfold terms
  rw [hf.mul]
  exact CommSemiring.mul_comm _ _

/-- Entrywise sparsity implies dependence only on the listed slots. -/
theorem local_of_entries (all : Schedule S) (f : Op K S) (hf : Linear f) (s : S)
    (l : List S) (support : ∀ i, f (delta i) s ≠ 0 → i ∈ l) : Local f s l := by
  have full : Local f s all.entries := fun x y e => by
    rw [show x = y from funext (fun i => e i (all.covers i))]
  intro x y e
  rw [← row_sum f hf s _ full x,← row_sum f hf s _ full y]
  apply Panel.total_congr
  intro i _
  by_cases z : f (delta i) s = 0
  · simp [z,Semiring.zero_mul]
  · rw [e i (support i z)]

def addRow (f : Op K S) (s : S) (l : List S) (bound : l.length ≤ P) : Row K S P where
  main := (s,1)
  extra := (uniq l).map fun i => (i,f (delta i) s)
  fit := by rw [List.length_map]; exact Nat.le_trans (uniq_length l) bound

theorem read_row (f : Op K S) (hf : Linear f) (s : S) (l : List S)
    (h : Local f s l) (bound : l.length ≤ P) (v : Vec K S) :
    (addRow f s l bound).eval v = v s + f v s := by
  unfold Row.eval
  simp only [addRow,Row.read,Semiring.one_mul,GradedExpansion.Plan.sumOn,List.map_map,
    Function.comp_def]
  exact congrArg (v s + ·) (row_sum f hf s l h v)

theorem source (f : Op K S) (s : S) (l : List S) (bound : l.length ≤ P)
    (a : S × K) (h : a ∈ (addRow f s l bound).extra) : a.1 ∈ l := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  exact (mem_uniq _ _).mp hi

end ThinMatmul.Window
