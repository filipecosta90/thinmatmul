import RationalStopBill
import RationalGrades
import RationalStopFill
import RationalWindow

/-! At fixed base seed the table is constant, the tensor exponent varies.
The runtime consumes only integer scores, even though the proof of the
original arithmetic bound uses real exponential moments. -/
set_option autoImplicit false
namespace ThinMatmul.RationalStop.Integer
open WindowPower StoppedList BudgetTransfer
universe u
variable {K : Type u} [Lean.Grind.CommRing K] {S J : Type} [DecidableEq S]
    {I x y k P r t : ℕ}

theorem generated (a : Unpadded.Layout J S) (fs : List (Layer.Step K S P))
    (ports : Ports J S K I x y k (r^t) t)
    (γ : ℚ) (n : ℕ) (bs : List (Band S ℚ)) (large : 2 ≤ a.slots.size) :
    let s := a.slots
    let T := records s t γ n bs
    let D := materialize a fs ports T (good s t γ n bs)
    let A := data a fs (bs.map real) ports n (γ:ℝ)
    D = A ∧
    (expanded D fs.length).flatMap Prod.fst = A.wires fs.length ∧
    bill s t γ n bs D fs.length ≤
      constant bs fs.length * (r^t+1)*(s.size^t)^(P*fs.length+4) := by
  intro s T D A
  have e : D = A := materialize_eq _ _ _ _ _ _
  exact ⟨e,(expanded_eq D _).trans (congrArg (fun z => z.wires fs.length) e),
    fixed s t γ n bs large D fs.length⟩

theorem actual {n d C m W : ℕ} {pad : ℝ} (a : Seed n d I x y k C m W pad)
    (large : 2 ≤ a.layout.slots.size) :
    ∃ bs : List (Band a.S ℚ), a.bands = bs.map real ∧
    ∀ (t : ℕ) (dummy : Input (I^t) (x^t) (y^t)),
    let γ := (d:ℚ)/(n:ℚ)^2
    let fs := IntegralLayers.cleared a.X
    let s := a.layout.slots
    let T := records s t γ n bs
    let D := materialize a.layout fs (a.wiring t dummy) T (good s t γ n bs)
    let A := data a.layout fs a.bands (a.wiring t dummy) n (Stage.rate n d)
    D = A ∧
    (expanded D fs.length).flatMap Prod.fst = A.wires fs.length ∧
    bill s t γ n bs D fs.length ≤
      constant bs fs.length * (a.r^t+1)*(s.size^t)^(a.P*fs.length+4) := by
  obtain ⟨bs,e⟩ := seed a
  refine ⟨bs,e,?_⟩
  intro t dummy γ fs s T D A
  have h := generated (r:=a.r) a.layout fs (a.wiring t dummy) γ n bs large
  have eq : A = data a.layout fs (bs.map real) (a.wiring t dummy) n (γ:ℝ) := by
    unfold A
    rw [e,show (γ:ℝ) = Stage.rate n d by simp [γ,Stage.rate]]
  rw [eq]; exact h

end ThinMatmul.RationalStop.Integer
