import LiveReturn
import ChainTicket

/-! Every occurrence in a packed chain identifies one of the three
chronological runs. The attached list of jobs determines its block cuts. -/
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
open SingleRun (Three)
open PackedBranch (Group)
open BudgetTransfer (Packed)
open ChainRows (Occurs)
variable {L d : ℕ} {a : Three n d μ} {bs : List (List Job)}
    {U W : Shapes s} {g : Group s (n^50) bs (PackedFourier.loan s n) U W}

theorem follows_mem {T : Trace s n μ} {ts : List Ticket} {ls : List (List ℕ)}
    (h : List.Forall₂ (RunLoans.Aligned T) ls ts) (mem : t ∈ ts) :
    ∃ l ∈ ls, ZeroTilt.Aligned T l t := by
  induction h with
  | nil => simp at mem
  | cons v _ ih =>
    rcases List.mem_cons.mp mem with eq|mem
    · subst t
      exact ⟨_,List.mem_cons_self,v⟩
    obtain ⟨l,hl,e⟩ := ih mem
    exact ⟨l,List.mem_cons_of_mem _ hl,e⟩

theorem run_mem {u : ℕ} {T : Trace u n μ} {ts : List Ticket}
    (h : RunLoans.Follows T ts) (mem : Ticket.mk s bs ∈ ts)
    (pos : 0 < u) (bound : u ≤ 2*d) :
    0 < s ∧ s ≤ 2*d ∧ ∃ T : Trace s n μ, ∃ l ∈ mesh n, ZeroTilt.Aligned T l ⟨s,bs⟩ := by
  obtain ⟨l,hl,align⟩ := follows_mem h mem
  have eq : s = u := align.1
  subst u
  exact ⟨pos,bound,T,l,List.mem_reverse.mp hl,align⟩

theorem actual (b : Packed L a plain) (seen : Occurs g b.path.built.path) :
    0 < s ∧ s ≤ 2*d ∧ ∃ T : Trace s n μ, ∃ l ∈ mesh n, ZeroTilt.Aligned T l ⟨s,bs⟩ := by
  have hn := b.path.built.hn
  have ge := Population.mesh_size (show 257 ≤ n by omega)
  have dn : n ≤ d := (Nat.le_mul_of_pos_right _ ge.1).trans
    ((Nat.le_mul_of_pos_right _ (Population.ell_pos _)).trans b.path.built.hd)
  obtain ⟨f,mid,_,hi,all⟩ := SingleRun.partition (by omega) dn
  rcases List.mem_append.mp seen.mem with mem|mem
  · rcases List.mem_append.mp mem with mem|mem
    · exact run_mem b.path.matchJobs.a₁ mem f (by omega)
    · exact run_mem b.path.matchJobs.a₂ mem (by omega) (by omega)
  · exact run_mem b.path.matchJobs.a₃ mem (by omega) (by omega)

end
end ThinMatmul.LiveCap
