import WindowBody
set_option maxHeartbeats 400000
set_option maxRecDepth 3800
namespace ThinMatmul.ChainRows.Explicit
open IntegralAlgebra
open IntegralAlgebra.BodyColumns
open IntegralAlgebra.BodyColumns.Ready (Room valid)
open PackedRestriction (Row Slot Eval Dimensions Wire)
open PackedReserve (Within embed)
open PackedFourier (Table forward backward)
variable {m C b d : ℕ} {hm : 0 < m} {U : Type}
  {P A L R : Dimensions} {ok : U → Prop} {q : Table (K hm) P d}

open IntegralLayers (Factor Coeff)
attribute [local instance] Lean.Grind.Semiring.natCast
open PackedRestriction (wires positions)

section
variable {S T : Type} [DecidableEq T]
def padding (s : Schedule S) (j : S ↪ T)
    (f : Factor (extension hm).h (m : E m) S C) :
    Factor (extension hm).h (m : E m) T C where
  exponent := f.exponent
  rows t := match s.entries.find? (fun i => decide (j i = t)) with
    | some i => (f.rows i).map j
    | none => Layer.Row.single t (Coeff.integral _ _ _ 0)

theorem padding_eq (s : Schedule S) (j : S ↪ T) :
    padding (hm:=hm) (C:=C) s j = Action.extend j := by
  funext f
  unfold padding Action.extend
  congr 1
  funext t
  cases check : s.entries.find? (fun i => decide (j i = t)) with
  | none =>
    have ne : ¬∃ i, j i = t := by
      rintro ⟨i,e⟩
      have bad := List.find?_eq_none.mp check i (s.covers i)
      simp [e] at bad
    rw [dite_eq_right ne]
  | some i =>
    have e : j i = t := of_decide_eq_true
      (List.find?_some (p:=fun i => decide (j i = t)) check)
    have h : ∃ i, j i = t := ⟨i,e⟩
    rw [dite_eq_left h,j.injective (h.choose_spec.trans e.symm)]
end

def canon {a : Fin 3} {f : Slot → Wire P d → K hm}
    (cap : Within d P R) (z : Action hm C b (3*d) d (valid d A L a) f)
    (nd : ∀ x ∈ positions d A L a, ∀ y ∈ positions d A L a, z.place x = z.place y → x = y) :
    Grid hm C b d A L P R cap a f := by
  let fs := z.fs.map (padding ⟨wires P d,PackedReserve.wires_all P d⟩ ⟨embed cap,PackedReserve.embed_inj cap⟩)
  let j := fun x => embed cap (z.place x)
  have eq : fs = (Grid.make cap z rfl rfl nd).fs := by
    unfold fs
    rw [padding_eq]
    rfl
  have place : j = (Grid.make cap z rfl rfl nd).place := funext (fun i => (ColumnX.make_place cap z rfl rfl nd i).symm)
  exact {
    fs := fs
    place := j
    depth := by rw [eq];exact (Grid.make cap z rfl rfl nd).depth
    exp := by rw [eq]; exact (Grid.make cap z rfl rfl nd).exp
    bits := by rw [eq]; exact (Grid.make cap z rfl rfl nd).bits
    eval := by rw [eq,place]; exact (Grid.make cap z rfl rfl nd).eval
    distinct := by rw [place]; exact (Grid.make cap z rfl rfl nd).distinct }

def project {a : Fin 3} {n k : ℕ} {f : Slot → Wire P d → K hm}
    (cap : Within d P R) (z : Action hm C b n k (valid d A L a) f)
    (h : n = 3*d) (p : k = d)
    (nd : ∀ x ∈ positions d A L a, ∀ y ∈ positions d A L a, z.place x = z.place y → x = y) :
    Grid hm C b d A L P R cap a f := by
  subst n k
  exact canon cap z nd

theorem project_place {a : Fin 3} {n k : ℕ} {f : Slot → Wire P d → K hm}
    (cap : Within d P R) (z : Action hm C b n k (valid d A L a) f)
    (h : n = 3*d) (p : k = d)
    (nd : ∀ x ∈ positions d A L a, ∀ y ∈ positions d A L a, z.place x = z.place y → x = y)
    (x : Slot) : (project cap z h p nd).place x = embed cap (z.place x) := by
  subst n k
  rfl

variable (r : Ready hm C b P d q) (v : Digits hm q) (e : Room A L P d) (cap : Within d P R)
def gridY : Grid hm C b d A L P R cap 1 q.atY :=
  project cap (Y r v e) (by omega) (by omega) (by
    intro x hx y hy eq
    rw [Y_place,Y_place] at eq
    exact r.Y_inj e hx hy eq)

theorem gridY_place (x : Slot) :
    (gridY r v e cap).place x = (r.right e cap).place x := by
  rw [gridY,project_place,Y_place,Ready.right,ColumnX.make_place]

def gridZ : Grid hm C b d A L P R cap 2 q.atZ :=
  project cap (Z r v e) (by omega) (by omega) (by
    intro x hx y hy eq
    rw [Z_place,Z_place] at eq
    exact r.Z_inj e hx hy eq)

theorem gridZ_place (x : Slot) :
    (gridZ r v e cap).place x = (r.out e cap).place x := by
  rw [gridZ,project_place,Z_place,Ready.out,ColumnX.make_place]

end ThinMatmul.ChainRows.Explicit
