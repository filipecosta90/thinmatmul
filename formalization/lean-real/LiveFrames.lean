import Adaptive
import LiveTimed

/-! Ordered stamps determine the width and orientation needed by
the two routed methods and the one X-held method. -/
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

variable {s n d : ℕ} {a : RunClock.Config} {c : Counts} {z : Adaptive}
  {w : State s c} {F G : Shapes s}
  {ls us vs : List (List ℕ)} {b : List ℕ}
open PackedHistory (Batch)
open ReaderPolicy.DyadicBlock (itinerary)
variable {e : Stamp} {j : Job} {jobs : List Job} {q : Plan s jobs F G}

def rightLeg (j : Job) : Fin 3 :=
  if j.sw then j.batch.right else j.batch.left

def outLeg (j : Job) : Fin 3 :=
  if j.sw then j.batch.left else j.batch.right

theorem Fits.positive (f : Fits a e j) : 0 < j.r ∧ 0 < e.1.u-1 := by
  rw [f.stride]
  have := f.valid.1
  exact ⟨f.valid.2,by omega⟩

theorem Fits.cases (f : Fits a e j) :
    let m := e.1.u-1
    0 < j.r ∧ 0 < m ∧
    ((e.2.1 = false ∧ ReaderSwap.p false m = j.p+1 ∧ j.b=m*j.r ∧ rightLeg j=0) ∨
     (e.2.1 = true ∧ ReaderSwap.p true m = j.p+1 ∧ j.c=m*j.r ∧ outLeg j=0) ∨
     (e.2.1 = true ∧ ReaderSwap.p true m = j.p+1 ∧ j.a+1=m*j.r ∧ j.batch.held=0)) := by
  refine ⟨f.positive.1,f.positive.2,?_⟩
  obtain ⟨p,r,v⟩ := e
  have held := f.held
  have turn := f.turn
  cases r with
  | false =>
    refine Or.inl ⟨rfl,f.count,f.width,?_⟩
    unfold rightLeg Batch.right Batch.left
    rw [turn,held]
    cases v <;> simp only <;> cases a.chooseZ p <;> decide
  | true =>
    cases v with
    | false =>
      refine Or.inr (.inl ⟨rfl,f.count,f.width,?_⟩)
      unfold outLeg Batch.right Batch.left
      rw [turn,held]
      simp only; cases a.chooseZ p <;> decide
    | true => exact .inr (.inr ⟨rfl,f.count,f.width,f.held⟩)

theorem Exact.locate {ps : List Pair} (good : Exact a ps jobs) (mem : j ∈ jobs) :
    ∃ e, e.1 ∈ ps ∧ Fits a e j := by
  have aux {es : List Stamp} {jobs : List Job} (h : List.Forall₂ (Fits a) es jobs)
      (mem : j ∈ jobs) : ∃ e ∈ es, Fits a e j := by
    induction h with
    | nil => simp at mem
    | cons x _ ih =>
      rcases List.mem_cons.mp mem with rfl|mem
      · exact ⟨_,List.mem_cons_self,x⟩
      obtain ⟨e,he,f⟩ := ih mem
      exact ⟨e,List.mem_cons_of_mem _ he,f⟩
  obtain ⟨e,he,f⟩ := aux good mem
  obtain ⟨p,hp,eq⟩ := List.mem_flatMap.mp he
  refine ⟨e,?_,f⟩
  simp only [steps,List.mem_cons,List.not_mem_nil,or_false] at eq
  rcases eq with rfl|rfl|rfl|rfl <;> exact hp

theorem Marked.size (h : Marked a b q) (hn : 257 ≤ a.n) (j : Job) (mem : j ∈ jobs) :
    j.p+1 ≤ a.n^2 := by
  obtain ⟨e,hp,f⟩ := h.ordered.locate mem
  obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp hp
  have u := (Dyadic.band_range (List.mem_reverse.mp hk)).2.1
  have v : Dyadic.visits k (level a.n) ≤ r a.n :=
    Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _)
  have r := (Population.mesh_size hn).2.1
  have sq : 5*a.n ≤ a.n^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)
  have count := f.count
  unfold ReaderSwap.p ReaderSwap.a1 at count
  split at count <;> omega

theorem Marked.itinerary (h : Marked a b q) :
    ∃ b₀, b = List.range' b₀ b.length ∧ b₀ + b.length ≤ a.n ∧
      List.Forall₂ (Fits a) ((ReaderPolicy.DyadicBlock.itinerary
        (level a.n) b₀ b.length).flatMap steps) jobs := by
  obtain ⟨b₀,eq,le,_⟩ := h.policy
  refine ⟨b₀,eq,le,?_⟩
  have e : ReaderPolicy.DyadicBlock.itinerary (level a.n) b₀ b.length = pairs a.n b := by
    conv_rhs => rw [eq]
    rfl
  rw [e]
  exact h.ordered

end
end ThinMatmul.LiveCap
