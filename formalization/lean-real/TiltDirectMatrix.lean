import TiltDirectTables
import TowerSetup
import TowerMod

/-! Direct integral matrices. Build the structure tensor from the
modulus once, then multiply the rows by stored integer columns. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6300
set_option cleanup.letToHave false
namespace ThinMatmul.BudgetTransfer.Flat.Direct
open Lean.Grind Transpose GroupedRect
open BoundedBank (Allowed)
open IntegralAlgebra SmoothOrders
open AlgebraDots (save)
variable {m n : ℕ} {R : Type}
local notation "r" => Fourier.rank (orders m)

def basis (hm : 0 < m) : AlgebraDots.Table (r) :=
  let a := Digits.setup m hm
  let z := a.out.1
  let e : z.1 = orders m := congrArg Sigma.fst a.ok
  e ▸ z.2

private theorem take_basis {l : List Fourier.Order}
    (p : Σ s : List Fourier.Order, AlgebraDots.Table (Fourier.rank s))
    (e : p.1 = l) (h : p = Digits.stage l) :
    (e ▸ p.2 : AlgebraDots.Table (Fourier.rank l)) = Digits.table l := by
  subst p
  rfl

theorem basis_eq (hm : 0 < m) : basis hm = AlgebraDots.constants (tower m).D :=
  (take_basis _ _ (Digits.setup m hm).ok).trans (Digits.table_eq _)

theorem natural (c : Coeff m) :
    AlgebraDots.coordinates (tower m).D (unpack (m:=m) c) = c.read :=
  funext (Modular.coord_restore c.read)

def column (T : AlgebraDots.Table (r)) (c : Coeff m) :=
  save fun i => save (AlgebraDots.matrix T c.read i)

theorem column_eq (hm : 0 < m) (c : Coeff m) :
    column (m:=m) (basis hm) c = Scales.build (unpack (m:=m) c) := by
  rw [Scales.build,natural,basis_eq]
  rfl

def programs (hm : 0 < m) (ws : List (Coeff m)) :=
  let T := basis hm
  ws.map fun c => Dense.network (Schedule.fin (r)) (Schedule.fin (r))
    (List.nodup_finRange _) (List.nodup_finRange _) (column (m:=m) T c)

theorem programs_eq (hm : 0 < m)
    {gs : List (Gate (E m) R)} {ws : List (Coeff m)}
    (e : scalars gs = ws.map (unpack (m:=m))) :
    programs hm ws = (scalars gs).map (BatchBuilder.Cells.mult (tower m).D) := by
  rw [e,List.map_map]
  unfold programs
  apply List.map_congr_left
  intro c _
  rw [column_eq,Function.comp_apply,Scales.right]

def depth (c : Coeff m) :=
  (Finset.univ.sup fun i => (c.read i).natAbs.log2)+1

theorem depth_eq (c : Coeff m) : depth (m:=m) c = Scales.bits (unpack (m:=m) c) := by
  have e := natural (m:=m) c
  unfold AlgebraDots.coordinates at e
  unfold depth Scales.bits
  rw [← e]

def matrixBill (n : ℕ) (ws : List (Coeff m)) :=
  (ws.map fun c => (r) * ((r) * (2*(r))) * (depth (m:=m) c + commonBits n + 1)^2).sum

private theorem work (gs : List (Gate (E m) R)) :
    ((scalars gs).map (Scales.work n)).sum = Scales.charges n gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    unfold Scales.charges at ih ⊢
    cases g <;> simp [scalars,coeff] at ih ⊢ <;> exact ih

theorem charge_eq (n : ℕ)
    {gs : List (Gate (E m) R)} {ws : List (Coeff m)}
    (e : scalars gs = ws.map (unpack (m:=m))) :
    matrixBill (m:=m) n ws = Scales.charges n gs := by
  rw [← work,e,List.map_map]
  simp only [matrixBill,Function.comp_def,Scales.work_eq,depth_eq]

end ThinMatmul.BudgetTransfer.Flat.Direct
