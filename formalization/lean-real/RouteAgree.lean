import Adaptive
import RouteProject
namespace ThinMatmul.LiveChart.Ticket
open PackedBranch (Job Shapes Dots Plan config)
open PackedBranch.Parallel (Method Flow Split)
open PackedBranch.Parallel.Physical (Step basis)
open IntegralAlgebra (K extension)
open ThinMatmul.Dyadic (Pair level)
open Adaptive (cfg)
open LiveCap (Site Stamp)
open LiveCap.Inventory
open Cut (Piece)
open PackedHistory (Policy History Batch Rank)
open ReaderPolicy (ideal)
open scoped Classical
noncomputable section
variable {m n d s k I t : ℕ} {hm : 0 < m} {z : Adaptive}
    {jobs₀ jobs : List Job} {F₀ F G : Shapes s} {A V W : Dots}
    {u : Site n d s jobs₀ A} {p : Piece u F₀} {ps : List (Piece u F₀)}
    {A₀ : Dots} {e : Stamp} {es ts : List Stamp}
    {x : Board s n k (stamps n p.1 ++ ts) A₀} {y : Board s n k ((e::es) ++ ts) V}
    {j : Job} {method : Method (K hm) j}
    {f : Layout u I F₀} {stepInfo : ReaderPolicy.Frame ℕ}
open ReaderPolicy ReaderPolicy.Shared
open ReaderResidue (Digits)
open BlockVariance (Reader)
open BlockVariance.Reader (Space Cursor)
open IntegralAlgebra (E)
variable {D D' : Eyes x I} {T : Ticket z p}
    {κ : Residues.Keys p.2.ps} {ξ η : Space (readers (p:=p) m κ)}
    {a : PackedBranch.Layout s j} {h : Rank j.batch}

variable (π : T.Project m t D κ ξ) (ρ : T.Project m (t+1) D' κ η)
    (hit : ideal T.reader T.ranks [] t = some stepInfo)
    (batch : stepInfo.batch = j.batch)
    (roots : stepInfo.roots = a.active.roots.map Fin.val)
    (sl : Slice a h (T.readerSetup m κ) ((T.readerSetup m κ).canonical T.ranks) t η ξ)
    (ledger : sl.Ledger T.ranks stepInfo D.M D'.M D.U D'.U)

include π ρ hit batch roots ledger in
theorem agrees_iff (pass : D.wait = D'.wait) :
    sl.agrees ↔ Stable a t (axis j.batch) D D' := by
  have idle := idle_test π ρ hit roots sl
  have live := live_test π ρ batch sl ledger
  constructor
  · rintro ⟨h,g⟩
    have off := fun l => (idle l).mp (h l)
    have active := fun i => (live i).mp (g i)
    refine ⟨pass,?_,?_,fun l => (off l).2.2 _,fun l => (off l).2.1⟩
    · unfold Keeps
      rw [a.split.all]
      refine ⟨fun i k hk => ?_,fun l k _ => (off l).1 k⟩
      apply (active i).1 k
      rcases hk with ne|⟨l,eq⟩
      · exact ne
      have abs := congrArg a.split.read eq
      rw [a.split.at_pos,a.split.at_pos] at abs
      contradiction
    · exact funext ((a.split.all _).mpr ⟨fun i => (active i).2,fun l => (off l).2.2 _⟩)
  · rintro ⟨_,deck,all,fields,poly⟩
    refine ⟨fun l => (idle l).mpr ⟨fun k => deck _ k (.inr ⟨l,rfl⟩),poly l,?_⟩,
      fun i => (live i).mpr ⟨fun k h => deck _ k (.inl h),congrFun all _⟩⟩
    intro b
    by_cases h : b = axis j.batch
    · rw [h];exact fields l
    have eq : b = !axis j.batch := by cases b <;> cases a : axis j.batch <;> simp [a] at *
    rw [eq];exact congrFun all _

theorem stride (p : Piece u F₀) {t : ℕ} (lt : t < (stamps n p.1).length) :
    ReaderResidue.stride (level n) p.2.base ∣ (stamps n p.1)[t].1.h := by
  have mem := List.getElem_mem (l:=stamps n p.1) lt
  conv at mem => lhs;rw [clock_order]
  obtain ⟨q,hq,occ⟩ := List.mem_flatMap.mp mem
  have eq : (stamps n p.1)[t].1 = q := by
    simp only [LiveCap.steps,List.mem_cons,List.not_mem_nil,or_false] at occ
    rcases occ with e|e|e|e <;> rw [e]
  rw [eq]
  exact DyadicBlock.itin_divides _ _ _ _ hq

open ReaderResidue (label stride_pos)
open PackedBranch.Parallel (branchLabel)

include hit batch roots in
theorem residues {l l' : p.2.Local}
    (lt : t < (stamps n p.1).length)
    (old : T.Seen m t D l) (new : T.Seen m (t+1) D' l')
    (rank : T.got[t]?.getD [] = (a.active.exchange h).map Fin.val)
    (live : 0 ≠ j.batch.held)
    (shift : j.r = (stamps n p.1)[t].1.h)
    (same : Stable a t (axis j.batch) D D')
    (respect : ∀ i d (hd : 0 < d), d ∣ j.r →
      (branchLabel d (Split.bits a.active h i)).run (label hd (D.M (a.position i))) =
        label hd (D'.M (a.position i))) :
    ((p.2.parts m).get l).1 = ((p.2.parts m).get l').1 := by
  apply T.same_residue m lt old new
  rw [a.split.all]
  constructor
  · intro i
    have e : choice 0 T.reader T.ranks (a.position i).val t =
        some (Split.bits a.active h i) := by
      have test : stepInfo.reads 0 (a.position i).val := by
        rw [Frame.reads,batch,roots]
        exact ⟨live,active_mem a i⟩
      simp only [choice,hit,Option.filter_some,decide_eq_true test,↓reduceIte,Option.map_some]
      change some (decide ((a.position i).val ∈ T.got[t]?.getD [])) = _
      rw [rank,marked]
    have ok := respect i _ (stride_pos (level n) p.2.base) (by rw [shift]; exact stride p lt)
    change label _ (D'.M (a.position i)) = if choice _ _ _ (a.position i).val _ = _ then _ else _
    simp only [e,← ok];cases Split.bits a.active h i <;> rfl
  · intro i
    let j := a.split.pos (.inr i)
    have test : ¬stepInfo.reads 0 j.val := by
      unfold ReaderPolicy.Frame.reads
      rw [roots];exact fun e => passive_out a i e.2
    simp [choice,hit,test,j,← same.2.2.2.2 i]

end
end ThinMatmul.LiveChart.Ticket
