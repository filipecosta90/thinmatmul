import ThinMatmul.ClockReplay
import ZeroTiltChain
import RunTicket
import IntegralPackedChain

/-! From root lengths to a common chain of packed groups, with the
same three traces that supply the integer copy and dot counts. -/
namespace ThinMatmul.ClockPlan
open PackedHistory RunClock
open ThinMatmul.Dyadic (Pair)
open SingleRun (Trace)
open ZeroTilt (FromRoot expected)
open Population (ell r)
open IntegralAlgebra (Prepared)
open BudgetTransfer (traces)
noncomputable section
variable {μ : ℕ}
variable {n s d : ℕ} {z : Pair → Bool} {c : Counts}

private theorem compiled (hn : 4 ≤ n) (hm : 0^2 ≤ n)
    (ps : List Pair) (nd : ps.Nodup) (w : State s c) (v : History ((ActualGains.cfg n z).batches ps c)) :
    ps.flatMap (expected ((ActualGains.cfg n z).trace hn hm ps w v)) = script (ActualGains.cfg n z) ps c := by
  induction ps generalizing c with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨i,j,u,t,v⟩ := v
    let f := (ActualGains.cfg n z).rule p false
    let g := (ActualGains.cfg n z).rule p true
    let w₀ := w.side ((ActualGains.cfg n z).chooseZ p)
    let w₁ := (w₀.move f i j).turn
    let w₂ := (w₁.move g u t).turn.side ((ActualGains.cfg n z).chooseZ p)
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons,script]
    congr 1
    · simp [expected,Config.trace,Config.logs,RunClock.record,tags]
    · refine Eq.trans ?_ (ih nd w₂ v)
      rw [List.flatMap_def,List.flatMap_def]
      apply congrArg List.flatten
      apply List.map_congr_left
      intro q h
      have nq : q ≠ p := by rintro rfl; contradiction
      simp only [expected,Config.trace,Config.logs,nq,↓reduceIte]
      rfl

private theorem root (hn : 257 ≤ n) (z : Pair → Bool) :
    ∃ y u, y+u+1 = 2^n ∧ ∀ s (v : History ((ActualGains.cfg n z).run s)),
      FromRoot ((ActualGains.cfg n z).runTrace hn (by simp) s v) y u := by
  let a := ActualGains.cfg n z
  obtain ⟨y,u,shape,play⟩ := Route.initial_policy a (Dyadic.path (Dyadic.level n) n)
  refine ⟨y,u,shape,fun s v => ?_⟩
  obtain ⟨jobs,B,h,l,e,bound,_⟩ := play s
  refine ⟨jobs,B,h,l,bound,?_⟩
  have eq : a.route = (Dyadic.schedule (Dyadic.level n) n).reverse :=
    SharpGains.itinerary_eq _ _
  have h := compiled (z := z) (show 4 ≤ n by omega) (by simp)
    a.route (RunClock.no_repeat _ _ _) (start s) v
  conv_lhs at h => arg 2; rw [eq]
  conv_rhs at h => arg 2; rw [eq]
  exact e.trans h.symm

/-- This witness is fixed before the excluded prime and orders.
It specifies all root lengths, splits, passive factors and crops. -/
structure Realization (a : SingleRun.Three n d μ) where
  y : ℕ
  u : ℕ
  size : y+u+1 = 2^n
  ts : List PackedFourier.Ticket
  us : List PackedFourier.Ticket
  vs : List PackedFourier.Ticket
  G : PackedBranch.Shapes (2*d)
  matchJobs : RunLoans.Tickets a ts us vs
  sizes : ZeroTilt.SizedTickets n (ts++us++vs)
  built : Prepared n d μ a (ts++us++vs) (fun _ => MultiState.rootX y u) G

theorem realize (hn : 513 ≤ n) (hd : n*r n*ell n ≤ d) (hu : d ≤ n^5)
    (z : Pair → Bool) : Nonempty (Realization (traces hn d z)) := by
  have ge : 257 ≤ n := by omega
  have nd : n ≤ d := (Nat.le_mul_of_pos_right _ (Population.mesh_size ge).1).trans
    ((Nat.le_mul_of_pos_right _ (Population.ell_pos _)).trans hd)
  obtain ⟨y,u,sz,all⟩ := root ge z
  obtain ⟨ts,us,vs,G,A,B,C,e,g,szJobs,⟨path⟩⟩ :=
    ZeroTilt.chain (traces hn d z) ge nd (all _ _) (all _ _) (all _ _)
  refine ⟨⟨y,u,sz,ts,us,vs,G,⟨A,B,C⟩,szJobs,hn,by simp,hd,hu,path,e,?_,g⟩⟩
  intro i
  change y+1+(u+1)-1 ≤ 2^n
  omega

end
end ThinMatmul.ClockPlan
