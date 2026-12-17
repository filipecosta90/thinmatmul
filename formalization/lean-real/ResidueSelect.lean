import ResidueSelectOutput

/-! Read a coefficient by step, destination and edge ordinal. Ordinal
zero is the main edge and ordinal j+1 is the j-th extra. A missing
step or edge returns none. The selected arithmetic expression is the
input to the modular solver. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6200
namespace ThinMatmul.IntegralAlgebra.Modular.Expr.Select
open Initial Layer
open BudgetTransfer.AlgebraDots (coordinates)
open SmoothOrders (needed lengthAt Reserved)
variable {M h P : ℕ} {hm : 0 < M} {S A B : Type}
variable {fs : Moves M S} {gs : StepList hm S P}

def read (fs : Moves M S) (d : ℕ) (z : S) (j : ℕ) : Option (S × Expr M) :=
  fs[d]?.bind fun f => (f z)[j]?

def target (gs : StepList hm S P) (d : ℕ) (z : S) (j : ℕ) : Option (S × E M) :=
  (IntegralLayers.cleared gs)[d]?.bind fun g => (edges (g z))[j]?

def Same (R : A → B → Prop) : Option A → Option B → Prop
  | some a, some b => R a b
  | none, none => True
  | _, _ => False

theorem paired {xs : List A} {ys : List B} {R : A → B → Prop} (ok : List.Forall₂ R xs ys)
    (i : ℕ) : Same R xs[i]? ys[i]? := by
  induction ok generalizing i with
  | nil => exact True.intro
  | cons e _ ih =>
    cases i with
    | zero => exact e
    | succ i => exact ih i

theorem Emits.read_eq (ok : Emits hm h fs gs) (d : ℕ) (z : S) (j : ℕ) :
    Same (Named hm h) (read fs d z j) (target gs d z j) := by
  have f := paired ok d
  unfold read target
  cases e : fs[d]? <;> cases g : (IntegralLayers.cleared gs)[d]? <;> rw [e,g] at f
  · exact True.intro
  · exact False.elim f
  · exact False.elim f
  · exact paired (f z) j

def lookup (hm : 0 < M) (h : ℕ) (fs : Moves M S) (d : ℕ) (z : S) (j : ℕ) :=
  (read fs d z j).map fun u => (u.1,solve hm (M*(3*h)) u.2)

def quotePrice (hm : 0 < M) (h : ℕ) (fs : Moves M S) (d : ℕ) (z : S) (j : ℕ) :=
  ((read fs d z j).map fun u => solveCharge hm (axisSize M h+1) (M*(3*h)) u.2).getD 0

def Exact (hm : 0 < M) (h k : ℕ) (fs : Moves M S) (gs : StepList hm S P) : Prop :=
  ∀ d z j,
    lookup hm h fs d z j =
      (target gs d z j).map (fun y => (y.1,coordinates (tower M).D y.2)) ∧
    quotePrice hm h fs d z j ≤ (axisSize M h+1+2)^k ∧
    ∀ u ∈ read fs d z j, u.2.size ≤ axisSize M h+1 ∧ u.2.Safe (axisSize M h+1) (M*(3*h))

theorem priced : ∃ k, ∀ {M h P : ℕ} {hm : 0 < M} {S : Type}
    {fs : Moves M S} {gs : StepList hm S P}, Emits hm h fs gs → Exact hm h k fs gs := by
  obtain ⟨k,solve_ok⟩ := solve_polynomial
  refine ⟨k,?_⟩
  intro M h P hm S fs gs ok d z j
  have e := ok.read_eq d z j
  unfold lookup quotePrice
  cases a : read fs d z j <;> cases b : target gs d z j <;> rw [a,b] at e
  · simp
  · exact False.elim e
  · exact False.elim e
  · rename_i u y
    obtain ⟨eq,sz,ev,bits⟩ := (show Named hm h u y from e)
    obtain ⟨v,safe,price⟩ := solve_ok hm (by unfold axisSize; omega)
      (by unfold axisSize; omega) u.2 sz _ ev bits
    simp only [Option.map_some,Option.getD_some,v,eq,Option.mem_def,Option.some.injEq]
    exact ⟨trivial,price,fun w hw => hw ▸ ⟨sz,safe⟩⟩

theorem actual :
    ∃ k : ℕ,
      (∀ {M n H p : ℕ} {gs : SingleRun.Lists} {W : needed n gs → ℕ}
        (R : Reserved n H (lengthAt n gs) p M W) (t : ℕ),
        Exact R.1 (radius n) k (packet R t)
          (Replay.integralSteps _ (Replay.clear R t))) ∧
      (∀ {M n : ℕ} {hm : 0 < M} (l : Axes hm) (a : Replay.Decisions l)
        (q : ColumnX.Good n l), Exact hm (radius n) k (columns l a n) (ColumnX.stageOf l a q).fs) := by
  obtain ⟨k,all⟩ := priced
  exact ⟨k,fun R t => all (packet_emits R t),fun l a q => all (columns_emit l a q)⟩

end ThinMatmul.IntegralAlgebra.Modular.Expr.Select
