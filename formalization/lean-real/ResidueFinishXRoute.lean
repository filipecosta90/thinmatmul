import ResidueFinishXNumber

/-! Finite searches for the pre- and post-wires. Every lookup searches
one list of integer records. No search over the coefficient ring or
over arbitrary functions occurs. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
namespace ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
open Initial.Replay (Decisions)
open Initial.Replay.GradeMeter (dims)
open Population (ell)
open ColumnX (Good volume Address port layoutOf ordered padded)
open SingleRun.Spare (reserved)
variable {M n d b v N : ℕ} {hm : 0 < M} {B U : Type}

abbrev Point (n d b v : ℕ) := Fin b × Fin (reserved n d) × Fin v
def points (n d b v : ℕ) : Schedule (Point n d b v) :=
  (Schedule.fin b).pair ((Schedule.fin (reserved n d)).pair (Schedule.fin v))

def location (ds : List ℕ) (u : Point n d b v) :=
  slotNumber n d ds u.1.val u.2.1.val u.2.2.val

def locate (s : Schedule U) (key : U → ℕ) (val : U → ℕ) (i : Fin N) : Option ℕ :=
  (s.entries.find? (fun u => decide (key u = i.val))).map val

theorem locate_exact (s : Schedule U) (key val : U → ℕ) (f : Fin N → Option (Fin N))
    (fit : ∀ u, val u < N) (rel : ∀ i y, f i = some y ↔ ∃ u, key u = i.val ∧ val u = y.val)
    (i : Fin N) : locate s key val i = (f i).map Fin.val := by
  unfold locate
  cases r : s.entries.find? (fun u => decide (key u = i.val)) with
  | none =>
    cases e : f i with
    | none => rfl
    | some z =>
      obtain ⟨u,hu,_⟩ := (rel i z).mp e
      have no := List.find?_eq_none.mp r u (s.covers u)
      simp [hu] at no
  | some u =>
    have h := List.find?_some r
    have hu : key u = i.val := of_decide_eq_true h
    rw [(rel i ⟨val u,fit u⟩).mpr ⟨u,hu,rfl⟩]
    rfl

variable (l : Axes hm) (a : Decisions l) (hn : 513 ≤ n)
    (q : Good n l) (fit : l.length ≤ d*ell n^2) (e : B ≃ Fin b)
    (src dst : Address l B n d ↪ Fin N)
    (enough : b * padded n d * volume l ≤ N)

def ordinal (l : Axes hm) (a : Decisions l) (q : Good n l) (e : B ≃ Fin b) (d : ℕ) :
    Address l B n d ≃ Point n d b (volume l) :=
  e.prodCongr ((Equiv.refl _).prodCongr (ordered l a q))

def inputPort (i : Fin N) := ((layoutOf l a hn fit enough).get i).bind
  (ColumnX.getInput l a hn q fit e src)
def outputPort (i : Fin N) := (ColumnX.getOutput l a hn q fit e dst i).map
  (layoutOf l a hn fit enough).put

theorem location_eq (u : Point n d b (volume l)) :
    location (dims l) u = ((layoutOf l a hn fit enough).put
      (port l hn fit e ((ordinal l a q e d).symm u))).val := by
  rw [number_eq l a hn q]
  exact (congrArg (location (dims l)) ((ordinal l a q e d).apply_symm_apply u)).symm

theorem pre_physical (i y : Fin N) :
    inputPort l a hn q fit e src enough i = some y ↔
    ∃ u : Point n d b (volume l), location (dims l) u = i.val ∧
      (src ((ordinal l a q e d).symm u)).val = y.val := by
  let r := ordinal l a q e d
  let p := layoutOf l a hn fit enough
  unfold inputPort
  rw [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨z,hz,hy⟩
    obtain ⟨x,rfl,rfl⟩ := (input_iff l a hn q fit e src _ _).mp hy
    refine ⟨r x,?_,congrArg (fun u => (src u).val) (r.symm_apply_apply x)⟩
    rw [location_eq l a hn q fit e enough]
    change (p.put (port l hn fit e (r.symm (r x)))).val = _
    rw [r.symm_apply_apply,p.inv i _ hz]
  · rintro ⟨u,hi,hy⟩
    rw [location_eq l a hn q fit e enough] at hi
    have ee := Fin.ext hi
    refine ⟨port l hn fit e (r.symm u),?_,(input_iff l a hn q fit e src _ _).mpr
      ⟨_,rfl,Fin.ext hy⟩⟩
    rw [← ee,p.read]

theorem post_physical (i y : Fin N) :
    outputPort l a hn q fit e dst enough i = some y ↔
    ∃ u : Point n d b (volume l), (dst ((ordinal l a q e d).symm u)).val = i.val ∧
      location (dims l) u = y.val := by
  let r := ordinal l a q e d
  let p := layoutOf l a hn fit enough
  rw [outputPort,Option.map_eq_some_iff]
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨x,rfl,rfl⟩ := (output_iff l a hn q fit e dst _ _).mp hz
    refine ⟨r x,congrArg (fun u => (dst u).val) (r.symm_apply_apply x),?_⟩
    rw [location_eq l a hn q fit e enough]
    exact congrArg (fun y => (p.put (port l hn fit e y)).val) (r.symm_apply_apply x)
  · rintro ⟨u,hi,hy⟩
    rw [location_eq l a hn q fit e enough] at hy
    exact ⟨_,(output_iff l a hn q fit e dst _ _).mpr ⟨_,Fin.ext hi,rfl⟩,Fin.ext hy⟩

end ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
