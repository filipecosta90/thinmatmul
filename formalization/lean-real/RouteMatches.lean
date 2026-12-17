import Adaptive
import RouteCodes
import RouteAgree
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
variable {w : Fin s → ℕ} {P : Type} {old : Input P method w} {new : Output P a method w h}

theorem alignY (side : j.batch.held = if j.sw then 1 else 2)
    (meet : Match (cfg n z) e method) (exact : ExactMethod method)
    {w : ℕ} {bit : Bool} (c : Cell bit)
    (p : NextY method w bit) (q : PrevY method w)
    (ok : c.D.n c.k = method.n ∧ c.Align w j.r method.second (newCode bit p) (oldCode q)) :
    c.MatchY method w p q := by
  obtain ⟨v,hv,hr,count,size,rfl⟩ := methodY method side meet exact
  have hv : c.D.n c.k = v := ok.1
  subst v
  exact ⟨ok.2,hr,count,size,rfl⟩

include π ρ hit batch ledger in
theorem matchesY (X : InY a) (Y : OutY a h) (side : j.batch.held = if j.sw then 1 else 2)
    (lt : t < (stamps n p.1).length)
    (meet : Match (cfg n z) (stamps n p.1)[t] method)
    (exact : ExactMethod method)
    (width : w = T.widths t (axis j.batch))
    (meas : Measured a method w h old new (fun i => (X i).val) (fun i => (Y i).val) t D D') :
    matchedY a method w h old new X Y sl.cells := by
  intro i
  exact alignY side meet exact (sl.cells i)
    (Y i,new.1.2.2 i,(divide a method w h new.2).1 i)
    (X i,(LiveCap.Inventory.prepare P a method w old).2 i)
    (code_matches π ρ hit batch sl ledger lt meet width meas i)

theorem localY_entry (X : InY a) (Y : OutY a h)
    (r t' : Fin I) {Q : Type} (i k : Q)
    (matched : matchedY a method w h old new X Y sl.cells)
    (same : Same a method w h old new r t' i k ↔ sl.agrees) :
    (extension hm).h.map
      ((T.readerSetup m κ).layer ((T.readerSetup m κ).canonical T.ranks) t (Layer.delta η) ξ) =
      if Same a method w h old new r t' i k then (List.ofFn (localY a method w h old new X Y)).prod else 0 := by
  apply observeY a method w h old new X Y r t' i k
  have value : (extension hm).h.map
      ((T.readerSetup m κ).layer ((T.readerSetup m κ).canonical T.ranks) t (Layer.delta η) ξ) =
      if sl.stays then reading a h (K hm) sl.cells else 0 := by
    rw [sl.layer]
    split
    · exact Transport.reading_map (extension hm).h sl.cells (fun i => (sl.visit i).rank)
    exact (extension hm).h.zero
  rw [value]
  unfold ObserveY
  split
  · rename_i ok
    obtain ⟨test,fix⟩ := same.mp ok
    exact ⟨sl.cells,matched,fix,ite_eq_left test⟩
  · rename_i bad
    split
    · rename_i test
      obtain ⟨l,ne⟩ := Classical.not_forall.mp (show ¬∀ l, (sl.cells l).fixed from
        fun fixed => bad (same.mpr ⟨test,fixed⟩))
      exact zero_term _ l (((sl.cells l).valueY method _ _ (matched l)).trans (ite_eq_right ne))
    · rfl


theorem alignZ (side : j.batch.held = if j.sw then 2 else 1)
    (meet : Match (cfg n z) e method) (exact : ExactMethod method)
    {w : ℕ} {bit : Bool} (c : Cell bit)
    (p : NextZ method w bit) (q : PrevZ method w)
    (ok : c.D.n c.k = method.n ∧ c.Align w j.r method.second (newCode bit p) (oldCode q)) :
    c.MatchZ method w p q := by
  obtain ⟨v,hv,hr,count,size,rfl⟩ := methodZ method side meet exact
  have hv : c.D.n c.k = v := ok.1
  subst v
  exact ⟨ok.2,hr,count,size,rfl⟩

include π ρ hit batch ledger in
theorem matchesZ (X : InZ a) (Y : OutZ a h) (side : j.batch.held = if j.sw then 2 else 1)
    (lt : t < (stamps n p.1).length)
    (meet : Match (cfg n z) (stamps n p.1)[t] method)
    (exact : ExactMethod method)
    (width : w = T.widths t (axis j.batch))
    (meas : Measured a method w h old new (fun i => (X i).val) (fun i => (Y i).val) t D D') :
    matchedZ a method w h old new X Y sl.cells := by
  intro i
  exact alignZ side meet exact (sl.cells i)
    (Y i,new.1.2.2 i,(divide a method w h new.2).1 i)
    (X i,(LiveCap.Inventory.prepare P a method w old).2 i)
    (code_matches π ρ hit batch sl ledger lt meet width meas i)

theorem localZ_entry (X : InZ a) (Y : OutZ a h)
    (r t' : Fin I) {Q : Type} (i k : Q)
    (matched : matchedZ a method w h old new X Y sl.cells)
    (same : Same a method w h old new r t' i k ↔ sl.agrees) :
    (extension hm).h.map
      ((T.readerSetup m κ).layer ((T.readerSetup m κ).canonical T.ranks) t (Layer.delta η) ξ) =
      if Same a method w h old new r t' i k then (List.ofFn (localZ a method w h old new X Y)).prod else 0 := by
  apply observeZ a method w h old new X Y r t' i k
  have value : (extension hm).h.map
      ((T.readerSetup m κ).layer ((T.readerSetup m κ).canonical T.ranks) t (Layer.delta η) ξ) =
      if sl.stays then reading a h (K hm) sl.cells else 0 := by
    rw [sl.layer]
    split
    · exact Transport.reading_map (extension hm).h sl.cells (fun i => (sl.visit i).rank)
    exact (extension hm).h.zero
  rw [value]
  unfold ObserveZ
  split
  · rename_i ok
    obtain ⟨test,fix⟩ := same.mp ok
    exact ⟨sl.cells,matched,fix,ite_eq_left test⟩
  · rename_i bad
    split
    · rename_i test
      obtain ⟨l,ne⟩ := Classical.not_forall.mp (show ¬∀ l, (sl.cells l).fixed from
        fun fixed => bad (same.mpr ⟨test,fixed⟩))
      exact zero_term _ l (((sl.cells l).valueZ method _ _ (matched l)).trans (ite_eq_right ne))
    · rfl

end
end ThinMatmul.LiveChart.Ticket
