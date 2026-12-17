import ResidueFinishXKeys
import ResidueFinishXRun

/-! Tabulate the CRT permutation once by forward residues. Every ordinal
then retrieves one caller label. No CRT inversion algorithm is required. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7800
namespace ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
open Initial.Replay (Decisions)
open Initial.Replay.GradeMeter (dims formIssue)
open Population (ell)
open ColumnX (Good volume Address port layoutOf ordered padded sendLeft sendRight rows)
open SingleRun.Spare (reserved)
open SpareCopies (coords)
variable {M n d b v N : ℕ} {hm : 0 < M} {B U : Type}

open ColumnX (Code Supply gridPort GridAddr)
open PackedRestriction (Dimensions Eval Wire wires)
open PackedFourier (Table)
open BodyColumns.Ready (Room)
open PackedReserve (Within embed wires_all)
attribute [local instance] Lean.Grind.Semiring.natCast
variable {S : Type} {C c D : ℕ} {P A L R : Dimensions} {q : Table (K hm) P d}

def rekey (n D b v : ℕ) (slots : List S) (perm : S → ℕ)
    (data : Fin b → Fin (reserved n D) → S → ℕ) :=
  let table := slots.map fun i => (perm i,i)
  flat n D b v fun u =>
    ((table.find? (fun r => decide (r.1=u.2.2.val))).map (fun r => data u.1 u.2.1 r.2)).getD 0

theorem rekey_hit (slots : List S) (all : ∀ i : S, i ∈ slots) (perm : S → ℕ)
    (z : S ≃ Fin v) (hz : ∀ i,perm i = (z i).val)
    (data : Fin b → Fin (reserved n D) → S → ℕ) :
    rekey n D b v slots perm data = flat n D b v (fun u => data u.1 u.2.1 (z.symm u.2.2)) := by
  unfold rekey
  apply congrArg (flat n D b v)
  funext u
  simp only [List.find?_map,Function.comp_def]
  cases h : slots.find? (fun i => decide (perm i = u.2.2.val)) with
  | none =>
    have no := List.find?_eq_none.mp h _ (all (z.symm u.2.2))
    simp [hz] at no
  | some j =>
    have hit := List.find?_some h
    have e : perm j = u.2.2.val := of_decide_eq_true hit
    have a := z.symm_apply_eq.mpr (Fin.ext ((hz j).symm.trans e)).symm
    rw [a]
    rfl

variable (s : Supply hm n P d q) (r : BodyColumns.Ready hm C c P d q)
    (room : Room A L P d) (cap : Within d P R) (e : B ≃ Fin b)
    (port : GridAddr B n D R d ↪ Fin N)

def boundary (pre : Bool) :=
  rekey n D b (wires P d).length (wires P d) (fun i => (gridKey s r pre i).2)
    (fun x j i => (port (e.symm x,j,embed cap i)).val)

theorem boundary_eq (pre : Bool) :
    let u := s.left r room
    boundary s r cap e port pre =
      listLabels u.fs u.tests u.good e
        (gridPort cap port (if pre then u.source else u.target)) := by
  let u := s.left r room
  let z := (if pre then u.source else u.target).trans (ordered u.fs u.tests u.good)
  have p : ∀ i,(gridKey s r pre i).2 = (z i).val :=
    fun i => congrArg Prod.snd (left_key s r room pre i).symm
  unfold boundary
  rw [← u.volume_eq (wires P d) (PackedRestriction.wires_nd ..) (wires_all _ _),
    rekey_hit _ (wires_all _ _) _ z p]
  rfl

end ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
