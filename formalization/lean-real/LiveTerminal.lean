import Adaptive
import LiveFront

/-! At the last cut, no ranked jobs remain. The terminal X action
is the injection induced by the exact dot relabeling and the final
permutation of root indices. -/
namespace ThinMatmul.LiveChart
open PackedBranch (Job Shapes Dots Plan)
open PackedBranch.Parallel (Flow)
open IntegralAlgebra (K)
open ThinMatmul.Dyadic (Pair level)
open Adaptive (cfg)
open LiveCap (Site Stamp)
open LiveCap.Inventory (Board Mapped Path stamps baseWidths renew policyPair)
open Cut (Piece)
open PackedLink (natural)
noncomputable section
variable {m n d s k : ℕ} {hm : 0 < m} {z : Adaptive}
    {jobs₀ jobs : List Job} {F₀ F G : Shapes s} {A V W : Dots}
    {u : Site n d s jobs₀ A} {p : Piece u F₀} {ps : List (Piece u F₀)}
    {q : Plan s jobs F G} {f : Flow (K hm) s W q V}
open RunClock (Counts)
open PackedHistory (History)
open PackedBranch (returned)
open IntegralAlgebra.VectorBranch
open LiveCap.Inventory (Deck)
namespace Front
variable {c : Counts} {b : ℕ}
open PackedBranch (config)
open PackedBranch.Parallel
open MultiState (Shape)
open Interpolate (Reorders)
variable {X : Type} {I : ℕ}

def address (A : First I V F ↪ X) (x : (config I V F).X) : Option X :=
  (onRow I V F x).map A

theorem address_val (A : First I V F ↪ X) (x : First I V F) :
    address A x.val = some (A x) := by
  unfold address onRow
  split
  · rfl
  · rename_i h
    exact False.elim (h x.property)

theorem address_miss (A : First I V F ↪ X) (x : (config I V F).X)
    (bad : x ∉ Flow.rows I V F) : address A x = none := by
  simp only [address,onRow,dite_eq_right bad,Option.map_none]

def finishRows (ret : Relabel V W) {π : Fin s → Fin s} (perm : Reorders π) (eq : F = G ∘ π) :
    First I W G ↪ First I V F where
  toFun y := ⟨ret.wire 2 1 π y.val,ret.wire_mem _ _ eq Shape.x y.property⟩
  inj' := by
    intro x y h
    have e := congrArg Subtype.val h
    change ret.wire 2 1 π x.val = ret.wire 2 1 π y.val at e
    simp only [Relabel.wire,Prod.mk.injEq,Relabel.send_same] at e
    refine Subtype.ext (Prod.ext e.1 (Prod.ext e.2.1 (Prod.ext e.2.2.1 ?_)))
    funext i
    obtain ⟨j,rfl⟩ := PackedBranch.onto perm i
    exact congrFun e.2.2.2 j

theorem terminal_map {es : List Stamp} {x : Board s n k es V}
    (live : Mapped (cfg n z) [] [] x f) (I : ℕ) :
    ∃ e : First I W G ↪ First I V F, ∀ y : First I W G, ∀ h : History (jobs.map Job.batch),
      ∀ A : First I V F ↪ X, f.Simulates I h y.val (address A)
        (Physical.basis (some (A (e y)))) := by
  cases live with
  | @done _ _ _ π perm eq x ret =>
    let e := finishRows (I:=I) ret perm eq
    refine ⟨e,?_⟩
    intro y h A
    change Physical.basis (K:=K hm) (some (A (e y))) = Physical.basis (address A (e y).val)
    rw [address_val]

theorem terminal (N : Front hm z W G ([] : List (Piece u F₀)) c b) (I : ℕ) :
    ∃ e : First I W G ↪ N.Rows I, ∀ y : First I W G, ∀ h : History (N.jobs.map Job.batch),
      ∀ A : N.Rows I ↪ X, N.flow.Simulates I h y.val (address A)
        (Physical.basis (some (A (e y)))) :=
  terminal_map N.live I

end Front

end
end ThinMatmul.LiveChart
