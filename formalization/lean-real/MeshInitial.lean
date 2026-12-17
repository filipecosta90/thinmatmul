import MeshMove

/-! Traverse the dyadic move list from its terminal box. The startup
dimensions depend on the choice of directions, independently of the
number of roots. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
namespace ThinMatmul.Aspect.Splits.Mesh
open PackedBranch MultiState RunClock ClockPlan
open ThinMatmul.Dyadic (Pair)
open PackedHistory (Batch)
variable {s n m x y z l r : ℕ} {q : Pair} {c : Counts}


private theorem nil_eq (h : Dyadic.Path [] l r) : l = r := by cases h;rfl

private theorem prev {ps : List Pair} (h : Dyadic.Path (q::ps) l r) :
    q.Valid ∧ Dyadic.Path ps q.before r ∧ l = q.after := by
  cases h with
  | cons h p => exact ⟨h,p,rfl⟩

structure Instance (w : Choice) (ps : List Pair) (r x y z : ℕ) where
  X : ℕ
  Y : ℕ
  Z : ℕ
  dim : X+Y+Z+2=2*r
  jobs : ℕ → List Job
  acts : ∀ s, Play (jobs s) (List.replicate s (rootX Y Z)) (roots (counts w s ps) x y z)
  eq : ∀ s, (jobs s).map receipt = script w s ps

def run (w : Choice) : (ps : List Pair) → {l r x y z : ℕ} →
    Dyadic.Path ps l r → x+y+z+2 = 2*l → Instance w ps r x y z
  | [],l,r,x,y,z,path,sz =>
    ⟨x,y,z,sz.trans (congrArg (2*·) (nil_eq path)),fun _ => [],
      fun _ => .nil (by simp [roots,counts,copies]),fun _ => rfl⟩
  | q::ps,l,r,x,y,z,path,sz => by
    have hp := prev path
    have matchDim : x+y+z+2=2*q.after := sz.trans (congrArg (2*·) hp.2.2)
    let a := inc (w q) (2*q.h) x y z
    have e : a.1+a.2.1+a.2.2+2 = 2*q.before := by
      have := (Dyadic.Pair.moves hp.1).1
      unfold a inc
      cases w q <;> simp only <;> omega
    let prev := run w ps hp.2.1 e
    let next (s : ℕ) := one (w q) (counts w s ps) hp.1 matchDim
    refine ⟨prev.X,prev.Y,prev.Z,prev.dim,fun s => prev.jobs s ++ (next s).1,?_,?_⟩
    · intro s
      exact (prev.acts s).append (next s).2.1
    · intro s
      rw [List.map_append,prev.eq,(next s).2.2,script]

def initial (w : Choice) (n : ℕ) :
    Σ y : ℕ, Σ r : ℕ, {jobs : ℕ → List Job // y+r+1 ≤ 2^(n+1) ∧
      ∀ s, ∃ B, Play (jobs s) (List.replicate s (rootX y r)) B ∧
        (∀ b ∈ B, b.x=1 ∧ b.y=1 ∧ b.z=1) ∧ (jobs s).map receipt = script w s (pairs n)} := by
  let R := run w (pairs n) (x:=0) (y:=0) (z:=0) (Dyadic.path (Dyadic.level n) n) rfl
  refine ⟨R.Y,R.Z,R.jobs,?_,fun s => ⟨_,R.acts s,?_,R.eq s⟩⟩
  · rw [pow_succ']
    have dim := R.dim
    omega
  intro b hb
  simp [ClockPlan.roots,ClockPlan.copies] at hb
  rcases hb with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> decide

end ThinMatmul.Aspect.Splits.Mesh
