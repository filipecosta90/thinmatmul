import Adaptive
import ChainRouteOnly
import ChainRouteActual

/-! Inactive positions keep the raw monomial and both indices.
A batch held by X is the identity on all active phases. -/
namespace ThinMatmul.ReaderPolicy.Setup
open BlockVariance BlockVariance.Reader ReaderResidue
open PackedHistory (History)
open LiveCap.Inventory (idle_exact Idle idle_at)
open scoped Classical
noncomputable section
variable {R : Type} [Lean.Grind.CommRing R] {N t : ℕ} {l : List (Reader R N)}
    {a : Reader R N} {S : Setup l} {i : Cursor a l} {q : Word l}
    {v : History S.batches} {x y : Space l} {f : Frame ℕ}

theorem local_collect {y : Local a} {m m' : ℕ} {u u' : Bool → ℕ}
    (h : S.Records i q v t y m u) (g : S.Records i q v t y m' u') :
    m = m' ∧ ∀ b, u b = u' b := by
  obtain ⟨a,e,m₁,k⟩ := h.2
  obtain ⟨b,d,m₂,q'⟩ := g.2
  have eq := (S.station i q t y.1).chart.put_inj a b (e.trans d.symm)
  subst b
  refine ⟨m₁.symm.trans m₂,fun b => ?_⟩
  let c := Shared.front S.leg i.index S.policy v t
  have same := (k (c != b)).symm.trans (q' (c != b))
  change u (c != (c != b)) = u' (c != (c != b)) at same
  rw [show (c != (c != b)) = b by cases c <;> cases b <;> rfl] at same
  exact same

private theorem skip_step {p : Shape N} (snap : Snapshot p) (c : Option (Change N))
    (fits : ∀ u, c = some u → u.before = snap.now) (skip : c = none) :
    snap.step c fits = snap := by
  subst c
  obtain ⟨s,put,get,l,r⟩ := snap
  simp [Snapshot.step,Change.one,Chart.same,Chart.thenDo]

theorem station_idle (i : Cursor a l) (u : Local a) (idle : Idle t S q y i)
    (eq : u = i.read y) : S.station i q (t+1) u.1 = S.station i q t u.1 := by
  subst u
  have skip : (S.full i q).plan (i.read y).1 t = none := by
    unfold ReaderResidue.History.plan
    split
    · rename_i h
      let k : Fin a.m := ⟨t,h⟩
      have pick : ((S.history i k q).pick k (i.read y).1).map Safe.toChoice = none := idle h
      rw [S.restriction i k q _ _ (Nat.le_refl _)] at pick
      exact Option.map_eq_none_iff.mpr (Option.map_eq_none_iff.mp pick)
    · rfl
  rw [station,Snapshot.succ]
  exact skip_step _ _ _ skip

theorem step_idle {m : ℕ} {u : Bool → ℕ} (valid : S.Valid q v)
    (clock : S.layout = DyadicBlock.clock l) (hit : ideal S.policy v [] t = some f)
    (skip : ¬ f.reads S.leg i.index) (out : S.Records i q v (t+1) (i.read x) m u) :
    S.Records i q v t (i.read x) m u := by
  have past := S.earlier_shrink i v _ out.1 (Nat.le_succ _)
  have idle : Idle t S q x i := idle_exact valid clock hit skip past
  have old : Shared.front S.leg i.index S.policy v (t+1) = Shared.front S.leg i.index S.policy v t :=
    (Shared.remember_succ _ _ _ _ _ _ _ hit _).trans (ite_eq_right skip)
  have now := out.2
  rw [station_idle i _ idle rfl,old] at now
  exact ⟨past,now⟩

local instance (a : Reader R N) : DecidableEq (Sigma (Window.Point a.shape)) := a.eq

theorem idle_product [DecidableEq (Space l)] (x y : Space l)
    (all : ∀ {a} (i : Cursor a l), Idle t S q y i) :
    S.layer q t (Layer.delta x) y = Layer.delta x y := by
  have one : Maps.IsLinear (Maps.one l) := fun _ => ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  have eq := Maps.entry l _ one x y
  rw [Maps.unit] at eq
  rw [S.layer_entry]
  refine Eq.trans ?_ eq.symm
  refine congrArg List.prod (congrArg List.ofFn (funext fun j => ?_))
  exact idle_at t S q x y (Cursor.fromFin l j) (all _)

end
end ThinMatmul.ReaderPolicy.Setup

namespace ThinMatmul.LiveChart.Ticket
open PackedBranch (Job Dots Shapes)
open ThinMatmul.Dyadic (Pair level)
open LiveCap (Site Stamp steps)
open LiveCap.Inventory
open Adaptive (cfg)
open ReaderPolicy ReaderPolicy.DyadicBlock ReaderPolicy.Shared
open ReaderResidue (Shape)
open BlockVariance BlockVariance.Reader
open IntegralAlgebra (E)
open Cut
noncomputable section
variable {n d s m : ℕ} {V : Dots} {jobs : List Job} {F : Shapes s}
    {u : Site n d s jobs V} {z : Adaptive} {p : Piece u F}
    (T : Ticket z p) (m : ℕ) (r : Residues.Keys p.2.ps)

variable {t : ℕ} {M M' : Fin s → ℕ} {U U' : Bool → Fin s → ℕ}
    {x y : Space (readers (p:=p) m r)} {f : Frame ℕ}

theorem inactive {a : Reader (E m) n} (i : Cursor a (readers (p:=p) m r))
    (j : Fin s) (pos : i.index = j.val)
    (hit : ideal T.reader T.ranks [] t = some f)
    (idle : j.val ∉ f.roots ∨ f.batch.held = 0)
    (inp : (T.readerSetup m r).Image ((T.readerSetup m r).canonical T.ranks) T.ranks t y M U)
    (out : (T.readerSetup m r).Image ((T.readerSetup m r).canonical T.ranks) T.ranks (t+1) x M' U') :
    i.read x = i.read y ↔ (i.read x).1 = (i.read y).1 ∧ M j = M' j ∧ ∀ b, U b j = U' b j := by
  have skip : ¬f.reads (T.readerSetup m r).leg i.index := by
    rw [Frame.reads,pos]
    rcases idle with no|held
    · exact fun h => no h.2
    · exact fun h => h.1 held.symm
  have pre := inp i j pos
  have post := Setup.step_idle (T.checked m r).1 rfl hit skip (out i j pos)
  constructor
  · intro e
    rw [e] at post
    exact ⟨congrArg Sigma.fst e,Setup.local_collect pre post⟩
  rintro ⟨e,m,u⟩
  rw [m,show (fun b => U b j) = (fun b => U' b j) from funext u] at pre
  exact Setup.local_eq post pre e

theorem held [DecidableEq (Space (readers (p:=p) m r))]
    (hit : ideal T.reader T.ranks [] t = some f) (held : f.batch.held = 0)
    (inp : (T.readerSetup m r).Image ((T.readerSetup m r).canonical T.ranks) T.ranks t y M U)
    (x : Space (readers (p:=p) m r)) :
    (T.readerSetup m r).layer ((T.readerSetup m r).canonical T.ranks) t (Layer.delta x) y =
      Layer.delta x y :=
  Setup.idle_product x y (fun i => idle_exact (T.checked m r).1 rfl hit
    (fun h => h.1 held.symm) ((inp.phase (root_count m r)) i).1)

end
end ThinMatmul.LiveChart.Ticket
