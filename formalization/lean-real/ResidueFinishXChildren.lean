import ResidueFinishXFields

/-! Copy the two child tables from one input table by mixed-radix
index arithmetic, with no dependence on the run-time type of roots. -/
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


def readRight (x y : ℕ) (s : List ℕ) (j : Point n d b v) :=
  s[addr (reserved n d) (x*y) (j.1.val / x) j.2.1.val (j.1.val % x * y + j.2.2.val)]?.getD 0
def readLeft (x y : ℕ) (s : List ℕ) (j : Point n d b v) :=
  s[addr (reserved n d) (x*y) (j.1.val / y) j.2.1.val (j.2.2.val * y + j.1.val % y)]?.getD 0

def listLabels (l : Axes hm) (a : Decisions l) (q : Good n l) (e : B ≃ Fin b)
    (f : Address l B n d ↪ Fin N) := flat n d b (volume l) (labels l a q e f)

variable (l r : Axes hm) (a : Decisions (l++r)) (q : Good n (l++r))
    (dl : Decisions l) (dr : Decisions r) (ql : Good n l) (qr : Good n r)
    (e : B ≃ Fin b) (src : Address (l++r) B n d ↪ Fin N)

theorem parent_at (u : Fin b) (j : Fin (reserved n d)) (i : Fin (volume l)) (k : Fin (volume r)) :
    (listLabels _ a q e src)[addr (reserved n d) (volume l*volume r)
      u.val j.val (i.val*volume r+k.val)]?.getD 0 =
    (src (e.symm u,j,Initial.Replay.merge l r ((ordered l dl ql).symm i)
      ((ordered r dr qr).symm k))).val := by
  let z := Initial.Replay.merge l r ((ordered l dl ql).symm i) ((ordered r dr qr).symm k)
  have h := flat_at (labels _ a q e src) (u,j,ordered _ a q z)
  have eq : (ordered _ a q z).val = i.val*volume r+k.val := merged l r a q dl dr ql qr i k
  have vol : volume (l++r) = volume l * volume r := by simp only [volume,List.map_append,List.prod_append]
  change (listLabels _ a q e src)[addr (reserved n d) (volume (l++r))
    u.val j.val (ordered _ a q z).val]?.getD 0 =
    (src (e.symm u,j,(ordered _ a q).symm (ordered _ a q z))).val at h
  rw [eq,Equiv.symm_apply_apply] at h
  rw [← vol]
  exact h

theorem right_table :
    readRight (n:=n) (d:=d) (b:=b*volume l) (v:=volume r)
      (volume l) (volume r) (listLabels _ a q e src) =
      labels r dr qr ((e.prodCongr (ordered l dl ql)).trans finProdFinEquiv) (sendRight l r src) := by
  funext x
  exact parent_at l r a q dl dr ql qr e src x.1.divNat x.2.1 x.1.modNat x.2.2

theorem left_table :
    readLeft (n:=n) (d:=d) (b:=b*volume r) (v:=volume l)
      (volume l) (volume r) (listLabels _ a q e src) =
      labels l dl ql ((e.prodCongr (ordered r dr qr)).trans finProdFinEquiv) (sendLeft l r src) := by
  funext x
  exact parent_at l r a q dl dr ql qr e src x.1.divNat x.2.1 x.2.2 x.1.modNat

end ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
