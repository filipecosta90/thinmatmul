import Adaptive
import RouteMeasure
import LiveSpots
import ChainRouteUnused
import ChainRouteCoincide
import LivePartEntry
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


structure Project (T : Ticket z p) (m t : ℕ) (D : Eyes x I) (κ : Residues.Keys p.2.ps)
    (ξ : Space (readers (p:=p) m κ)) : Prop where
  image : (T.readerSetup m κ).Image ((T.readerSetup m κ).canonical T.ranks)
    T.ranks t ξ D.M D.U
  row : ∀ {a} (i : Cursor a (readers (p:=p) m κ)) (j : Fin s), i.index = j.val →
    deckRow _ D.deck j = List.ofFn (fun k => token ((i.read ξ).1 k))

def Seen (T : Ticket z p) (m t : ℕ) (D : Eyes x I) (l : p.2.Local) :=
  T.At m t D.deck D.M D.U l

theorem Seen.project {l : p.2.Local} (g : T.Seen m t D l) :
    T.Project m t D ((p.2.parts m).get l).1 ((p.2.parts m).get l).2 :=
  ⟨g.2,fun i h => At.row g i h⟩

theorem Seen.common {l : p.2.Local} (g : T.Seen m t D l)
    (eq : κ = ((p.2.parts m).get l).1) :
    ∃ ξ, T.Project m t D κ ξ ∧ (p.2.parts m).put κ ξ = l := by
  subst κ
  exact ⟨_,g.project,(p.2.parts m).right l⟩

theorem Project.at_digit (g : T.Project m t D κ ξ)
    {a} (i : Cursor a (readers (p:=p) m κ)) (j : Fin s) (pos : i.index = j.val)
    (k : Fin a.m) : (deckRow _ D.deck j)[k.val]? = some (token ((i.read ξ).1 k)) := by
  rw [g.row i j pos,List.getElem?_eq_getElem (by simp),List.getElem_ofFn]

theorem Project.agree (g : T.Project m t D κ ξ) (g' : T.Project m (t+1) D' κ η)
    {a} (i : Cursor a (readers (p:=p) m κ)) (j : Fin s) (pos : i.index = j.val)
    (k : ℕ) (lt : k < a.m) :
    (deckRow _ D.deck j)[k]? = (deckRow _ D'.deck j)[k]? ↔
    (i.read η).1 ⟨k,lt⟩ = (i.read ξ).1 ⟨k,lt⟩ := by
  rw [g.at_digit i j pos ⟨k,lt⟩,g'.at_digit i j pos ⟨k,lt⟩,Option.some.injEq,
    token_inj.eq_iff,eq_comm]

theorem Project.missing (g : T.Project m t D κ ξ)
    {a} (i : Cursor a (readers (p:=p) m κ)) (j : Fin s) (pos : i.index = j.val)
    (k : ℕ) (late : ¬ k < a.m) : (deckRow _ D.deck j)[k]? = none := by
  rw [g.row i j pos,List.getElem?_eq_none (by simpa using Nat.le_of_not_lt late)]

variable (π : T.Project m t D κ ξ) (ρ : T.Project m (t+1) D' κ η)
    (hit : ideal T.reader T.ranks [] t = some stepInfo)
    (batch : stepInfo.batch = j.batch)
    (roots : stepInfo.roots = a.active.roots.map Fin.val)
    (sl : Slice a h (T.readerSetup m κ) ((T.readerSetup m κ).canonical T.ranks) t η ξ)
    (ledger : sl.Ledger T.ranks stepInfo D.M D'.M D.U D'.U)

include π ρ hit roots in
theorem idle_test (l : Fin a.t) :
    sl.equal l ↔
    (∀ k : ℕ, (deckRow _ D.deck (a.split.pos (.inr l)))[k]? =
      (deckRow _ D'.deck (a.split.pos (.inr l)))[k]?) ∧
    D.M (a.split.pos (.inr l)) = D'.M (a.split.pos (.inr l)) ∧
    ∀ b, D.U b (a.split.pos (.inr l)) = D'.U b (a.split.pos (.inr l)) := by
  let u := a.split.pos (.inr l)
  let i := occurrence (l:=readers (p:=p) m κ) sl.len u
  have pos : i.index = u.val := Cursor.index_fromFin ..
  refine eq_comm.trans ((T.inactive m κ i u pos hit
    (.inl (by rw [roots]; exact passive_out a l)) π.image ρ.image).trans
      (and_congr ?_ Iff.rfl))
  constructor
  · intro same k
    rw [π.row i u pos,ρ.row i u pos,same]
  · intro same
    exact funext fun k => (π.agree ρ i u pos k.val k.isLt).mp (same k.val)

include π ρ batch ledger in
theorem live_test (l : Fin j.batch.s) :
    (sl.cells l).fixed ↔
    (∀ k : ℕ, k ≠ t → (deckRow _ D.deck (a.position l))[k]? =
      (deckRow _ D'.deck (a.position l))[k]?) ∧
    D.U (!axis j.batch) (a.position l) = D'.U (!axis j.batch) (a.position l) := by
  let u := a.position l
  let i := occurrence (l:=readers (p:=p) m κ) sl.len u
  have pos : i.index = u.val := Cursor.index_fromFin ..
  let w := sl.visit l
  have g := ledger l
  change (∀ k, k ≠ ⟨t,w.atDigit⟩ → w.new k = w.old k) ∧
    w.dst.2.1.val = w.src.2.1.val ↔ _
  change Visit.Ledger w _ _ _ _ _ _ at g
  rw [g.old,g.new,g.postOther,g.preOther,batch]
  refine and_congr ?_ eq_comm
  constructor
  · intro same k ne
    by_cases lt : k < ((readers (p:=p) m κ).get (Fin.cast sl.len.symm (a.position l))).m
    · exact (π.agree ρ i u pos k lt).mpr (same _ (fun h => ne (congrArg Fin.val h)))
    rw [π.missing i u pos k lt,ρ.missing i u pos k lt]
  · intro same k ne
    exact (π.agree ρ i u pos k.val k.isLt).mp (same k.val (fun h => ne (Fin.ext h)))

end
end ThinMatmul.LiveChart.Ticket
