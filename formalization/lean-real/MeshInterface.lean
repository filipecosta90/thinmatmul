import IntegerChoiceRoute
import TiltMeshCompiler

/-! The typed inputs to the three passes. Only the list of jobs,
its root sizes, the layout and its route carry runtime data. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5800
set_option cleanup.letToHave false
namespace ThinMatmul.Aspect.Splits.Mesh
open PackedBranch (Shapes batches Job Dots)
open PackedFourier (live)
open MultiState (Shape Split rootX Leg)
open Scale (Loan Route)
open Scale.Loan (trace)
open ClockPlan (Play)
variable {n d y r m : ℕ} {z : Leg → ℝ}

abbrev Start :=
  (w : Choice) → (n : ℕ) → Σ y r : ℕ, {jobs : ℕ → List Job //
    y+r+1 ≤ 2^(n+1) ∧ ∀ s, ∃ B, Play (jobs s) (List.replicate s (rootX y r)) B ∧
      (∀ b ∈ B, b.x=1 ∧ b.y=1 ∧ b.z=1) ∧ (jobs s).map receipt = script w s (pairs n)}

def Input {s n : ℕ} (T : Table s n) (y r : ℕ) (jobs : List Job) : Prop :=
  ∃ B, Play jobs (List.replicate s (rootX y r)) B ∧
    (∀ b ∈ B,b.x=1 ∧ b.y=1 ∧ b.z=1) ∧ jobs.map receipt = script T.choose s (pairs n)

abbrev Pass :=
  ∀ {s n d y r m t : ℕ} {z : Leg → ℝ} {T : Table s n},
    257 ≤ n → n*Population.r n*Population.ell n ≤ d → Stable z T → s ≤ 2*d →
      (π : Split m s t) → (E : Shapes t) → (L : Dots) → L = principal n d s z →
      (jobs : List Job) → Input T y r jobs →
      Σ (ts : List Loan) (G : Shapes s),
        {_q : Route m n ts (π.join (fun _ => rootX y r) E) (π.join G E) //
          live G ∧ Aligneds T d z ts ∧ trace ts=T.lists ∧ Permitted n d ts}

def cat {ts us : List Loan} {F G W : Shapes m}
    (p : Route m n ts F G) (q : Route m n us G W) : Route m n (ts++us) F W :=
  match p with
  | .done => q
  | .step π E g tail => .step π E g (cat tail q)

def bank (a b c n d s : ℕ) : Dots :=
  fun i => 2^(IntegerChoice.account n d s
    (IntegerChoice.areaSum a b c) (IntegerChoice.opposite a b c)
    (if i = 0 then .x else if i = 1 then .y else .z))

theorem bank_eq {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (e : z = ThinMatmul.Shape.z a b c) (n d s : ℕ) :
    bank a b c n d s = principal n d s z := by
  subst z
  funext i
  fin_cases i
  · exact (IntegerChoice.principal ha hb hc n d s .x).symm
  · exact (IntegerChoice.principal ha hb hc n d s .y).symm
  · exact (IntegerChoice.principal ha hb hc n d s .z).symm

end ThinMatmul.Aspect.Splits.Mesh
