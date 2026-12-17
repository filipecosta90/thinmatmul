import ResidueFinishXGridBuild

/-! Price the two CRT tables of a group. Even if each wire factors
all three columns afresh, there are only 3d factorizations per wire.
Charge a quadratic traversal of each prime-power vector, and for
each boundary point a full scan of the key list and slot list. A
group without passive copies builds no key list. -/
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

open BudgetTransfer.Flat.Sweep.Trial Cascade.Compile
open ColumnX (Supply GridAddr)
open PackedRestriction (Dimensions wires)
open PackedReserve (Within)
open PackedFourier (Table)
variable {D C c : ℕ} {P R : Dimensions} {q : Table (K hm) P d}

def splitPrice (M N : ℕ) :=
  partsPrice M M + 128*(M+2)^2*unitCost (M+N+2)

def swapsPrice (M N d y z : ℕ) :=
  2*((y+1)*(3*d)*splitPrice M N + 16*(y+z+1)*(N+d+24)*unitCost (M+N+d+2))

def prepPrice (M D N : ℕ) := swapsPrice M N (27*D) N N

theorem split_mono {m h j : ℕ} (e : M ≤ m) (t : h ≤ j) : partsPrice M h ≤ partsPrice m j := by
  unfold partsPrice listFee onePrice Digits.orderFee primeFee powFee divCost unitCost
  gcongr

theorem split_bound (s : Supply hm n P d q) (r : BodyColumns.Ready hm C c P d q)
    (a : Fin 3) (i : ℕ) (hi : i < d) :
    (parts hm (r.pos a i hi) (s.divides a i hi)).out.2 +
      128*((weights s r a i hi).length+1)^2*unitCost (M+N+2) ≤ splitPrice M N := by
  have x := Nat.le_of_dvd hm (s.divides a i hi)
  have h : (weights s r a i hi).length ≤ M+1 := by
    rw [weights,ordersOf_eq,List.length_map,(digits_spec _ _ _).2.2.1]
    exact Nat.lt_two_pow_self.le.trans ((SmoothOrders.cardinal_power _ (r.pos a i hi)).trans (by omega))
  exact Nat.add_le_add ((parts ..).paid.trans (split_mono le_rfl x))
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ h) 2)))

def initialCost (M n D N d b : ℕ) (P : Dimensions) :=
  let y := if b=0 then 0 else (wires P d).length
  let z := b*reserved n D*(wires P d).length
  swapsPrice M N d y z

theorem initial_le (cap : Within d P R) (dc : d ≤ 27*D)
    (enough : b*padded n D*(wires R d).length ≤ N) :
    initialCost M n D N d b P ≤ prepPrice M D N := by
  have pd : 0 < padded n D := Nat.pow_pos (Nat.succ_pos _)
  have small : b*padded n D*(wires P d).length ≤ N :=
    (Nat.mul_le_mul_left _ (ColumnX.wires_le cap)).trans enough
  have y : (if b=0 then 0 else (wires P d).length) ≤ N := by
    split
    · exact Nat.zero_le _
    · exact (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) pd)).trans small
  have sp : reserved n D ≤ padded n D := Nat.pow_le_pow_left (Nat.le_succ _) _
  have z : b*reserved n D*(wires P d).length ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ sp)).trans small
  unfold initialCost prepPrice swapsPrice unitCost
  dsimp only
  gcongr

theorem prep_mono {m t w : ℕ} (e : M ≤ m) (u : D ≤ t) (v : N ≤ w) :
    prepPrice M D N ≤ prepPrice m t w := by
  have h := split_mono e e
  unfold prepPrice swapsPrice splitPrice unitCost
  gcongr

theorem prep_poly {m t w : ℕ → ℕ} (e : Poly m) (u : Poly t) (v : Poly w) :
    Poly (fun i => prepPrice (m i) (t i) (w i)) := by
  have c := Poly.constant
  have g {x : ℕ → ℕ} (h : Poly x) : Poly (fun i => unitCost (x i)) :=
    (c 32).mul (((((h.add (c 2)).mul (h.add (c 2))).add h)).add (c 2))
  have a : Poly (fun i => partsPrice (m i) (m i)) := by
    obtain ⟨k,h⟩ := parts_poly
    obtain ⟨t,r⟩ := ((e.add (c 2)).power k)
    exact ⟨t,fun i => (h (m i)).trans (r i)⟩
  have b := a.add (((c 128).mul ((e.add (c 2)).power 2)).mul (g ((e.add v).add (c 2))))
  have d := (c 27).mul u
  exact (c 2).mul ((((v.add (c 1)).mul ((c 3).mul d)).mul b).add
    ((((c 16).mul ((v.add v).add (c 1))).mul ((v.add d).add (c 24))).mul
      (g (((e.add v).add d).add (c 2)))))

end ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
