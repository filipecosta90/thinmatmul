import Adaptive
import LiveLand

/-! Keep the clock records for individual pairs so that they remain
available after cutting a run into groups and blocks. -/
namespace ThinMatmul.LiveCap
open Population (ell r)
open ThinMatmul.Dyadic (level Pair)
open SingleRun (Trace mesh)
open PackedBranch (Job Shapes Dots Layouts Pools finalDots loan pools Plan Group Pooled)
open PackedFourier (Ticket)
open BlockVariance (parts)
open RunClock (Counts State)
open ClockPlan (Route At finish Stable)
open ZeroTilt (pairs tags tag expected)
open Adaptive (cfg)
noncomputable section
variable {μ : ℕ}

variable {s n d : ℕ} {a : RunClock.Config} {c : Counts} {z : Adaptive}
  {w : State s c} {F G : Shapes s}
  {ls us vs : List (List ℕ)} {b : List ℕ}
open ClockPlan (script)
open PackedHistory (History)
variable {ps qs : List Pair} {T : Trace s n μ}

def Logged (a : RunClock.Config) (T : Trace s n μ) : List Pair → Counts → Prop
  | [],_ => True
  | p::ps,c => expected T p = ClockPlan.tags a p c ∧ Logged a T ps (a.advance p c)

theorem Logged.split (h : Logged a T (ps++qs) c) :
    Logged a T ps c ∧ Logged a T qs (finish a c ps) := by
  induction ps generalizing c with
  | nil => exact ⟨trivial,h⟩
  | cons p ps ih =>
    rw [List.cons_append,Logged] at h
    obtain ⟨u,v⟩ := ih h.2
    exact ⟨⟨h.1,u⟩,v⟩

theorem Logged.labels (h : Logged a T ps c) :
    ps.flatMap (expected T) = script a ps c := by
  induction ps generalizing c with
  | nil => rfl
  | cons p ps ih =>
    rw [Logged] at h
    rw [List.flatMap_cons,script,h.1,ih h.2]

theorem Logged.congr (h : Logged a T ps c) {T' : Trace s n μ}
    (eq : ∀ p ∈ ps, expected T p = expected T' p) : Logged a T' ps c := by
  induction ps generalizing c with
  | nil => trivial
  | cons p ps ih =>
    rw [Logged] at h ⊢
    exact ⟨(eq p List.mem_cons_self).symm.trans h.1,ih h.2 (fun q hq => eq q (List.mem_cons_of_mem _ hq))⟩

theorem logged_clock (hn : 4 ≤ n) (hm : (z.M n)^2 ≤ n) (ps : List Pair)
    (nd : ps.Nodup) (w : State s c) (v : History ((cfg n z).batches ps c)) :
    Logged (cfg n z) ((cfg n z).trace hn hm ps w v) ps c := by
  induction ps generalizing c with
  | nil => trivial
  | cons p ps ih =>
    obtain ⟨i,j,u,t,v⟩ := v
    let f := (cfg n z).rule p false
    let g := (cfg n z).rule p true
    let w₀ := w.side ((cfg n z).chooseZ p)
    let w₁ := (w₀.move f i j).turn
    let w₂ := (w₁.move g u t).turn.side ((cfg n z).chooseZ p)
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
    rw [Logged]
    constructor
    · simp [expected,RunClock.Config.trace,RunClock.Config.logs,RunClock.record,ClockPlan.tags]
    · apply (ih nd w₂ v).congr
      intro q hq
      have neq : q ≠ p := by rintro rfl; contradiction
      simp only [expected,RunClock.Config.trace,RunClock.Config.logs,neq,↓reduceIte]
      rfl

theorem merged (n : ℕ) (ls : List (List ℕ)) :
    ls.reverse.flatMap (pairs n) = pairs n ls.flatten := by
  induction ls with
  | nil => simp [pairs]
  | cons b ls ih =>
    rw [List.reverse_cons,List.flatMap_append,List.flatMap_singleton,ih,List.flatten_cons]
    simp only [pairs,List.reverse_append,List.flatMap_append]

theorem merged_blocks (n : ℕ) (b : List ℕ) :
    (blocks n b).flatMap (pairs n) = pairs n b := by
  rw [blocks,merged,BlockVariance.parts_flat (Nat.pow_pos (Population.ell_pos n))]

theorem logged (hn : 257 ≤ n) (v : History ((cfg n z).run s)) :
    Logged (cfg n z) ((cfg n z).runTrace hn (z.hm n) s v)
      ((mesh n).reverse.flatMap (pairs n)) ⟨s,0,0⟩ := by
  rw [merged,mesh,BlockVariance.groups_flat
    (Nat.mul_pos (Population.mesh_size hn).1 (Population.ell_pos n)),List.range_eq_range']
  exact logged_clock (by omega) (z.hm n) _ (RunClock.no_repeat _ _ _) _ v

end
end ThinMatmul.LiveCap
