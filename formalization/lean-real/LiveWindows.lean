import LiveBlock

/-! The local obligations for a physical block on the actual clock. -/
namespace ThinMatmul.LiveCap
open Population (ell r ell_lower level_ell)
open ThinMatmul.Dyadic (level)
open SingleRun (Trace mesh)
open PackedBranch (Job Shapes Dots Layouts Pools finalDots loan pools)
open PackedFourier (Ticket)
open BlockVariance (Move blockMoves tuples parts)
noncomputable section
variable {μ : ℕ} {plain : Bool}

variable {n s : ℕ} {bands pre rest : List ℕ}
  {before after : List (List Job)} {jobs : List Job} {t : Ticket}
open PackedBranch (Group Plan Pooled returned batches events)
open PackedPool (input output)
open BudgetTransfer (Packed)
open SingleRun (Three)
open ChainRows (Occurs quotient)
open ChainRows.Prefix.Machine.Space (ActiveBlock)
open IntegralAlgebra (K)
open ReaderPolicy (Retention)
open SmoothOrders (Reserved lengthAt maxBits needed)
variable {bs : List (List Job)} {U W F G : Shapes s} {x : Pools} {V : Dots}
    {L d m p : ℕ} {a : Three n d μ} {w : needed n a.lists → ℕ}
    {g : Group s (n^50) bs (PackedFourier.loan s n) U W}
    {q : Plan s jobs F G} {ok : Pooled jobs (n^50) V x}

structure Site (n d s : ℕ) (jobs : List Job) (V : Dots) where
  tilt : ℕ
  bound : tilt^2 ≤ n
  T : Trace s n tilt
  bands : List ℕ
  before : List (List Job)
  after : List (List Job)
  hn : 513 ≤ n
  hs : 0 < s
  narrow : s ≤ 2*d
  hd : d ≤ n^5
  group : bands ∈ mesh n
  align : ZeroTilt.Aligned T bands ⟨s,before ++ jobs :: after⟩
  input_eq : V = dots n s before

namespace Site
variable (u : Site n d s jobs V)

def chunk := piece n u.bands u.before.length
def space := footprint s n u.chunk

theorem short : u.chunk ∈ parts (ell n^2) u.bands ∧ u.chunk.length ≤ ell n^2 := by
  let _ : Fact (u.tilt^2 ≤ n) := ⟨u.bound⟩
  have h := block u.hn u.hs u.group u.align
    (before := u.before) (jobs := jobs) (after := u.after) rfl 0
  exact ⟨h.1,h.2.1⟩

theorem large (i : Fin 3) :
    2^(28*scale s n) ≤ V i ∧ 2^(22*scale s n)*u.space ≤ V i := by
  let _ : Fact (u.tilt^2 ≤ n) := ⟨u.bound⟩
  have h := (block u.hn u.hs u.group u.align
    (before := u.before) (jobs := jobs) (after := u.after) rfl i).2.2
  rw [← u.input_eq] at h
  exact h

theorem capacity (i : Fin 3) (a : Retention n) (small : a.roots ≤ 7*n^6) :
    let F := input (events jobs i)
    let G := output (events jobs i)
    F ∣ u.space ∧ n^91*u.space < V i ∧ returned jobs (n^50) V i ≤ copies (V i) u.space F a * G := by
  let _ : Fact (u.tilt^2 ≤ n) := ⟨u.bound⟩
  have h := whole u.hn u.hs u.group u.align
    (before := u.before) (jobs := jobs) (after := u.after) rfl i a small
  rw [← u.input_eq] at h
  exact h

end Site

theorem site (b : Packed L a plain) (seen : Occurs g b.path.built.path)
    (atq : AtBlock q ok g before after) :
    ∃ u : Site n d s jobs V, u.before = before ∧ u.after = after := by
  obtain ⟨hs,narrow,T,bands,group,align⟩ := actual b seen
  rw [atq.cut.1] at align
  exact ⟨⟨μ,b.path.built.hm,T,bands,before,after,b.path.built.hn,hs,narrow,b.path.built.hu,
    group,align,atq.cut.2⟩,rfl,rfl⟩

theorem windows (b : Packed L a plain)
    (R : Reserved n (2^maxBits n) (lengthAt n a.lists) p m w)
    (reader : Group.Reader (K R.1))
    (build : ∀ {s : ℕ} {bs : List (List Job)} {U W : Shapes s}
      (g : Group s (n^50) bs (PackedFourier.loan s n) U W)
      (_hl : batches bs ∈ a.lists) (I : ℕ), Occurs g b.path.built.path →
      GroupSize.Regular U → 0 < SingleRun.issued n I (batches bs) →
      ∀ {jobs : List Job} {F G : Shapes s} {x : Pools} {V : Dots}
        (q : Plan s jobs F G) (ok : Pooled jobs (n^50) V x)
        (u : Site n d s jobs V), AtBlock q ok g u.before u.after →
        ActiveBlock n d reader (quotient n I bs)
          (Nat.pow_pos (by have := b.path.built.hn; omega)) q ok) :
    b.Windows R reader := by
  intro s bs U W g hl I seen reg positive
  apply all_blocks
  intro jobs F G x V before after q ok atq
  obtain ⟨u,h,k⟩ := site b seen atq
  exact build g hl I seen reg positive q ok u (by rw [h,k]; exact atq)

end
end ThinMatmul.LiveCap
