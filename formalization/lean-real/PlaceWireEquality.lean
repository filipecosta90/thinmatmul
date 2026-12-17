import PlaceWireLookup
import HistoryScheduleRoom

/-! Equality for all finite non-history coordinates. The size bound
uses the size of the scheduled physical row list. A zero factor is
harmless since there is then no scheduled row to compare. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost
open MultiState (Coord schedule scheduled)
open PackedDigit (cross_length)
open Cascade.Compile (Poly)
variable {s I U V A B X : ℕ} {f : Fin s → ℕ}

private theorem digits_le (xs : List ℕ) (pos : 0 < xs.prod) :
    ∀ a ∈ xs, a ≤ xs.prod := by
  induction xs with
  | nil => simp
  | cons u l ih =>
    rw [List.prod_cons] at pos ⊢
    intro k hk
    rcases List.mem_cons.mp hk with rfl|mem
    · exact Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left pos)
    exact (ih (Nat.pos_of_mul_pos_left pos) k mem).trans
      (Nat.le_mul_of_pos_left _ (Nat.pos_of_mul_pos_right pos))

theorem small_of_mem {z : Coord I U V s} (hz : z ∈ schedule I U V f) :
    Small (schedule I U V f).length.log2 z := by
  have p := List.length_pos_of_mem hz
  have hz' := scheduled.mp hz
  simp only [schedule,cross_length,List.length_finRange,BatchRestriction.axes_length] at p ⊢
  have a := Nat.pos_of_mul_pos_left p
  have b := Nat.pos_of_mul_pos_left a
  have c := Nat.pos_of_mul_pos_left b
  have x := Nat.le_mul_of_pos_left (U * (V * (List.ofFn f).prod)) (Nat.pos_of_mul_pos_right p)
  have y := Nat.le_mul_of_pos_left (V * (List.ofFn f).prod) (Nat.pos_of_mul_pos_right a)
  have w := Nat.le_mul_of_pos_left (List.ofFn f).prod (Nat.pos_of_mul_pos_right b)
  refine ⟨log_mono (z.1.isLt.le.trans (Nat.le_mul_of_pos_right _ a)),
    log_mono (z.2.1.isLt.le.trans ((Nat.le_mul_of_pos_right _ b).trans x)),
    log_mono (z.2.2.1.isLt.le.trans ((Nat.le_mul_of_pos_right _ c).trans (y.trans x))),?_⟩
  intro i
  exact log_mono ((hz' i).le.trans
    ((digits_le _ c _ (List.mem_ofFn.mpr ⟨i,rfl⟩)).trans (w.trans (y.trans x))))

def sameNat (x y : ℕ) : Invoice Bool :=
  ⟨decide (x = y), 4*(x.log2+y.log2+8)^2⟩

def sameFee (X : ℕ) := 4*(X+X+8)^2

theorem same_cost {x y : ℕ} (a : x.log2 ≤ X) (b : y.log2 ≤ X) :
    (sameNat x y).bits ≤ sameFee X :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add a b) _) _)

def checkAxes (x y : Fin s → ℕ) : List (Fin s) → Invoice Bool
  | [] => ⟨true,2⟩
  | i::l =>
    let t := sameNat (x i) (y i)
    let u := checkAxes x y l
    ⟨t.value && u.value,t.bits+u.bits+8⟩

theorem checkAxes_ok (x y : Fin s → ℕ) (l : List (Fin s)) :
    (checkAxes x y l).value = true ↔ ∀ i ∈ l, x i = y i := by
  induction l with
  | nil => simp [checkAxes]
  | cons a l ih =>
    simp [checkAxes,sameNat,ih]

theorem checkAxes_le (x y : Fin s → ℕ) (l : List (Fin s))
    (p : ∀ i, (x i).log2 ≤ X) (q : ∀ i, (y i).log2 ≤ X) :
    (checkAxes x y l).bits ≤ 2+l.length*(sameFee X + 8) := by
  induction l with
  | nil => simp [checkAxes]
  | cons a l ih =>
    rw [checkAxes,List.length_cons,Nat.succ_mul l.length]
    have := same_cost (p a) (q a)
    dsimp only
    omega

def equal (x y : Coord I U V s) : Invoice Bool :=
  let a := sameNat x.1.val y.1.val
  let b := sameNat x.2.1.val y.2.1.val
  let c := sameNat x.2.2.1.val y.2.2.1.val
  let m := checkAxes x.2.2.2 y.2.2.2 (List.finRange s)
  ⟨a.value && (b.value && (c.value && m.value)),a.bits+b.bits+c.bits+m.bits+16⟩

theorem equal_ok (x y : Coord I U V s) : (equal x y).value = true ↔ x = y := by
  simp only [equal,sameNat,Bool.and_eq_true,decide_eq_true_eq,checkAxes_ok,
    List.mem_finRange,forall_const,Prod.ext_iff,Fin.ext_iff,funext_iff]

def equalFee (s X : ℕ) := 3*sameFee X + (2+s*(sameFee X+8))+16

theorem equal_cost {x y : Coord I U V s} (p : Small X x) (q : Small X y) :
    (equal x y).bits ≤ equalFee s X := by
  have a := same_cost p.1 q.1
  have b := same_cost p.2.1 q.2.1
  have c := same_cost p.2.2.1 q.2.2.1
  have u := checkAxes_le _ _ (List.finRange s) p.2.2.2 q.2.2.2
  rw [List.length_finRange] at u
  simp only [equal,equalFee]
  omega

theorem equal_poly {a b : ℕ → ℕ} (p : Poly a) (q : Poly b) :
    Poly (fun i => equalFee (a i) (b i)) := by
  have c := Poly.constant
  have u := (c 4).mul (((q.add q).add (c 8)).power 2)
  exact (((c 3).mul u).add ((c 2).add (p.mul (u.add (c 8))))).add (c 16)

end ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost
