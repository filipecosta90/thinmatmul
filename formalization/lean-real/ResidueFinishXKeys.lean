import ResidueFinishXCRT

/-! A list of keys for the actual X transform, computable from the
three lists of orders. The input reverses exactly the middle leg. -/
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

open ColumnX (Code Supply)
open PackedRestriction (Dimensions Eval Wire Row)
open PackedFourier (Table)
open BodyColumns (Ready)
open BodyColumns.Ready (Room)
attribute [local instance] Lean.Grind.Semiring.natCast
variable {S : Type} {k f t C c : ℕ} {ok : U → Prop} {a : U → S}
    {F : U → S → K hm} {P A L : Dimensions} {q : Table (K hm) P d}

theorem key_cast (x : Code hm n k t ok a F) (h : f = t) (pre : Bool) (i : S) :
    codeKey (Eq.mpr (congrArg (fun p => Code hm n k p ok a F) h) x) pre i =
      codeKey x pre i := by
  subst f
  rfl

variable (s : Supply hm n P d q) (r : BodyColumns.Ready hm C c P d q) (a₀ : Fin 3)
    (x : U → Row) (fits : ∀ i, ok i → ∀ j < d, (x i j).toNat < P a₀ j)
    (k : ℕ) (h : k < d)

def weights (a : Fin 3) (i : ℕ) (hi : i < d) :=
  ordersOf hm (r.pos a i hi) (s.divides a i hi)

def digitKey (back : Bool) (i : Fin (P a₀ k)) :=
  chinese (weights s r a₀ k h) (if back then (Fourier.J i).val else i.val)

theorem direct_key (pre : Bool) (i : Fin (P a₀ k)) :
    codeKey (s.direct r a₀ x fits k h) pre i = digitKey s r a₀ k h false i := by
  have z := chinese_ix _ (s.good r a₀ k h)
    (finCongr (digits_spec hm (r.pos a₀ k h) (s.divides a₀ k h)).2.1.symm i)
  simp only [codeKey,order_ix,digitKey,weights,ordersOf_eq]
  cases pre <;> exact z

theorem inverse_key (pre : Bool) (i : Fin (P a₀ k)) :
    codeKey (s.inverse r a₀ x fits k h) pre i = digitKey s r a₀ k h pre i := by
  have z := chinese_ix _ (s.good r a₀ k h)
    (finCongr (digits_spec hm (r.pos a₀ k h) (s.divides a₀ k h)).2.1.symm
      (if pre then Fourier.J i else i))
  simp only [codeKey,order_ix,digitKey,weights,ordersOf_eq]
  cases pre <;> exact z

def axisKey (back : Bool) : (w : ℕ) → w ≤ d → Eval (P a₀) w → Key
  | 0,_,_ => emptyKey
  | w+1,hw,i => combineKeys (axisKey back w (Nat.le_of_succ_le hw) i.1)
      (digitKey s r a₀ w hw back i.2)

theorem read_key (pre : Bool) (w : ℕ) (hw : w ≤ d) (i : Eval (P a₀) w) :
    codeKey (s.read r a₀ x fits w hw) pre i = axisKey s r a₀ false w hw i := by
  induction w with
  | zero => rw [Supply.read];exact unit_key hm n ok pre i
  | succ w ih =>
    rw [Supply.read,axisKey]
    exact (key_cast _ (ColumnX.charge_succ ..) _ _).trans
      ((combine_keys ..).trans (congrArg₂ combineKeys (ih _ _) (direct_key ..)))

theorem recover_key (pre : Bool) (w : ℕ) (hw : w ≤ d) (i : Eval (P a₀) w) :
    codeKey (s.recover r a₀ x fits w hw) pre i = axisKey s r a₀ pre w hw i := by
  induction w with
  | zero => rw [Supply.recover];exact unit_key hm n ok pre i
  | succ w ih =>
    rw [Supply.recover,axisKey]
    exact (key_cast _ (ColumnX.charge_succ ..) _ _).trans
      ((combine_keys ..).trans (congrArg₂ combineKeys (ih _ _) (inverse_key ..)))

def gridKey (pre : Bool) (i : Wire P d) :=
  combineKeys (axisKey s r 0 false d le_rfl i.1)
    (combineKeys (axisKey s r 1 pre d le_rfl i.2.1) (axisKey s r 2 false d le_rfl i.2.2))

theorem key_degree (x : Code hm n t f ok a F) (h : t = k) (pre : Bool) (i : S) :
    codeKey (Eq.mp (congrArg (fun p => Code hm n p f ok a F) h) x) pre i =
      codeKey x pre i := by
  subst k
  rfl

theorem left_key (room : Room A L P d) (pre : Bool) (i : Wire P d) :
    codeKey (s.left r room) pre i = gridKey s r pre i := by
  let a := s.read r 0 Prod.fst (room.first 0) d le_rfl
  let b := s.recover r 1 (fun x : PackedRestriction.Slot => x.2.2) (room.third 0) d le_rfl
  let c := s.read r 2 (fun x : PackedRestriction.Slot => x.2.1) (room.second 0) d le_rfl
  let u := a.times (b.times c)
  have eq := key_degree d u (show 0+(d+0) = d by omega) pre i
  refine eq.trans ?_
  exact (combine_keys a _ pre i).trans (congrArg₂ combineKeys (read_key ..)
    ((combine_keys b c pre i.2).trans (congrArg₂ combineKeys (recover_key ..) (read_key ..))))

end ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
