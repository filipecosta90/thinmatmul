import ThinMatmul.WindowAxes
import ThinMatmul.WindowTrace

/-!
# The frozen computation is a tensor of local split products

A root's factor contains its own splits once each in increasing digit
order. Fixing the choices does not impose any separability assumption
on the input.
-/
namespace ThinMatmul.BlockVariance.Reader.Control
open Lean.Grind WindowShear SpareCopies
universe u
variable {K : Type u} [CommRing K] {N : Nat} {l : List (Reader K N)}
    (c : Control l) (q : Word l)
local instance (a : Reader K N) : DecidableEq (Sigma (Window.Point a.shape)) := a.eq

def lines (e : Event l) : Maps l :=
  Maps.line e.atRoot (c.select e q).map

def localList (es : List (Event l)) {a : Reader K N} (i : Cursor a l) : List (Split a) :=
  (es.filterMap i.slot).map fun k => (c.select ⟨a,i,k⟩ q : Split a)

def factors (es : List (Event l)) : Maps l :=
  fun i => Window.Split.original (c.localList q es i)

theorem factors_linear (es : List (Event l)) : Maps.IsLinear (c.factors q es) := by
  intro a i
  change Linear (Window.Split.original (c.localList q es i))
  generalize c.localList q es i = ss
  induction ss with
  | nil => exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  | cons h ss ih => exact h.linear.comp ih

theorem factors_step (e : Event l) (es : List (Event l)) :
    @factors K _ N l c q (e::es) = @Maps.after K _ N l (c.lines q e) (c.factors q es) := by
  funext a i
  change Window.Split.original (c.localList q (e::es) i) =
    Maps.line e.atRoot (c.select e q).map i ∘ Window.Split.original (c.localList q es i)
  by_cases h : e.atRoot.index = i.index
  · obtain ⟨b,j,t⟩ := e
    obtain ⟨rfl,rfl⟩ := j.equal i h
    simp only [localList,List.filterMap_cons,Cursor.slot_self,List.map_cons,Maps.same,
      Window.Split.original]
  · have skip : i.slot e = none := by
      cases eq : i.slot e with
      | none => rfl
      | some k => obtain rfl := (i.slot_eq e k).mp eq; exact (h rfl).elim
    rw [Maps.elsewhere _ _ _ h]
    simp only [localList,List.filterMap_cons,skip,Function.id_comp]

theorem frozen_tensor (es : List (Event l)) :
    c.frozen q es = Maps.tensor l (c.factors q es) := by
  induction es with
  | nil => exact (Maps.unit l).symm
  | cons e es ih =>
    have linear : Maps.IsLinear (c.lines q e) :=
      Maps.linear_line _ _ (c.select e q).linear
    change c.fixed q e ∘ c.frozen q es = _
    rw [ih,show c.fixed q e = Maps.tensor l (c.lines q e) from
      funext fun v => funext fun z => (Maps.single _ _ v z).symm,
      Maps.compose _ _ linear (c.factors_linear q es)]
    exact congrArg (@Maps.tensor K _ N l) (c.factors_step q e es).symm

def byRoot : Maps l := fun {a} i =>
  @Window.Split.original K _ N a.m a.D a.shape a.eq ((List.finRange a.m).map fun k => (c.select ⟨a,i,k⟩ q : Split a))

theorem calendar_tensor : c.frozen q c.calendar = Maps.tensor l (c.byRoot q) := by
  rw [c.frozen_tensor]
  apply congrArg (@Maps.tensor K _ N l)
  funext a i
  simp only [factors,localList,byRoot,i.timetable]

theorem tensor_on_trace (v : Vec K (Space l)) (h : ∀ e, c.Consistent q v e) :
    c.product c.calendar v = Maps.tensor l (c.byRoot q) v := by
  rw [c.on_trace q _ c.ordered v (fun e _ => h e),c.calendar_tensor]

end ThinMatmul.BlockVariance.Reader.Control
