import Adaptive
import LivePath

/-! Reduction of the physical window obligation to an actual clock block. -/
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
variable {plain : Bool}

variable {s n d : ℕ} {a : RunClock.Config} {c : Counts} {z : Adaptive}
  {w : State s c} {F G : Shapes s}
  {ls us vs : List (List ℕ)} {b : List ℕ}
open BudgetTransfer (Packed traces)
open ChainRows (Occurs quotient)
open ChainRows.Prefix.Machine.Space (ActiveBlock)
open IntegralAlgebra (K)
open SmoothOrders (Reserved lengthAt maxBits needed)
open PackedBranch (batches)
open PackedHistory (History Policy Batch)
open ReaderPolicy (Timetable)
open ReaderPolicy.DyadicBlock (itinerary)
variable {L m p : ℕ} {jobs : List Job} {U W : Shapes s}
  {bs before after : List (List Job)} {x : Pools} {V : Dots}
  {q : Plan s jobs F G} {ok : Pooled jobs (n^50) V x}
  {g : Group s (n^50) bs (PackedFourier.loan s n) U W}

theorem table_cast {l : List Batch} (ps : List Pair) (w : State s c)
    (e : a.batches ps c = l) (P : Policy (Fin s) l)
    (h : P = (e ▸ a.policy ps w)) (v : History l) (i : Fin s) :
    Timetable 0 (PackedLink.natural P) v i.val (RunClock.shift ps) ps := by
  subst l
  subst P
  exact a.timetable ps w v i

theorem Marked.clock (h : Marked a b q) :
    ∃ b₀, b = List.range' b₀ b.length ∧ b₀+b.length ≤ a.n ∧
      (∀ i, (F i).x = 2^(b₀+b.length)) ∧ (∀ i, (G i).x = 2^b₀) ∧
      let ps := itinerary (level a.n) b₀ b.length
      jobs.length = 4*ps.length ∧
      ∀ (v : History (jobs.map Job.batch)) (i : Fin s),
        Timetable 0 (PackedLink.natural q.policy) v i.val (RunClock.shift ps) ps := by
  obtain ⟨b₀,eq,fit,X,Y,c,w,e,same⟩ := h.policy
  refine ⟨b₀,eq,fit,X,Y,?_⟩
  have itin : itinerary (level a.n) b₀ b.length = pairs a.n b := by
    conv_rhs => rw [eq]
    rfl
  dsimp only
  rw [itin]
  constructor
  · rw [← List.length_map (f:=Job.batch) (as:=jobs),← e,a.length]
  · exact table_cast _ w e _ same

variable {hn : 513 ≤ n} {w₀ : needed n (Adaptive.traces hn d z).lists → ℕ}

theorem timed_site (b : Packed L (Adaptive.traces hn d z) plain) (good : Timed z b.path.built.path)
    (seen : Occurs g b.path.built.path) (atq : AtBlock q ok g before after) :
    ∃ u : Site n d s jobs V, u.before = before ∧ u.after = after ∧ Marked (cfg n z) u.chunk q := by
  obtain ⟨hs,narrow,_⟩ := actual b seen
  obtain ⟨T,bands,group,align,marked⟩ := good.visit seen
  rw [atq.cut.1] at align
  exact ⟨⟨z.M n,z.hm n,T,bands,before,after,hn,hs,narrow,b.path.built.hu,group,align,atq.cut.2⟩,
    rfl,rfl,marked atq⟩

theorem timed_windows (b : Packed L (Adaptive.traces hn d z) plain) (good : Timed z b.path.built.path)
    (R : Reserved n (2^maxBits n) (lengthAt n (Adaptive.traces hn d z).lists) p m w₀)
    (reader : Group.Reader (K R.1))
    (build : ∀ {s : ℕ} {bs : List (List Job)} {U W : Shapes s}
      (g : Group s (n^50) bs (PackedFourier.loan s n) U W)
      (_hl : batches bs ∈ (Adaptive.traces hn d z).lists) (I : ℕ), Occurs g b.path.built.path →
      GroupSize.Regular U → 0 < SingleRun.issued n I (batches bs) →
      ∀ {jobs : List Job} {F G : Shapes s} {x : Pools} {V : Dots}
        (q : Plan s jobs F G) (ok : Pooled jobs (n^50) V x)
        (u : Site n d s jobs V), AtBlock q ok g u.before u.after → Marked (cfg n z) u.chunk q →
        ActiveBlock n d reader (quotient n I bs)
          (Nat.pow_pos (by omega)) q ok) :
    b.Windows R reader := by
  intro s bs U W g hl I seen reg positive
  apply all_blocks
  intro jobs F G x V before after q ok atq
  obtain ⟨u,h,k,p⟩ := timed_site b good seen atq
  exact build g hl I seen reg positive q ok u (by rw [h,k]; exact atq) p

end
end ThinMatmul.LiveCap
