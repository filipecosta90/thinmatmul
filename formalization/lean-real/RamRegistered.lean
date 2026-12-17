import TraceBill
import FiniteDebitFrozen

/-! The frozen search returns exactly the offered script, and its
actual lookup charge is included in the tariff. -/
namespace ThinMatmul.WordRAM
open Cascade.Compile

def fromRows {a c b W : ℕ} (xs : List (List Entry)) :
    List (Meter.Run 3) → Option (Answer a c 3 b W W) × ℕ
  | [] => (none,0)
  | t::ts =>
    let r := Meter.searchPaid t a c b W W xs
    match r.1 with
    | some ans => (some ans,r.2)
    | none =>
      let tail := fromRows xs ts
      (tail.1,r.2+tail.2)

theorem fromRows_eq (a c b W : ℕ) (ts : List (Meter.Run 3)) :
    fromRows (Enumerate.generate 3 (a*c)) ts = Meter.start a c b W W ts := by
  rw [Enumerate.generated]
  induction ts with
  | nil => rfl
  | cons x xs ih =>
    rw [fromRows,Meter.start,ih]
    cases (Meter.searchPaid x a c b W W (trials 3 (a*c))).1 <;> rfl

def frozenOffer (t : List (Meter.Run 3)) (rate a b c : ℕ) :
    Option (Offer a b c) × ℕ :=
  let r := fromRows (a:=a) (c:=c) (b:=b) (W:=rate*(a*c)) (Enumerate.generate 3 (a*c)) t
  (r.1.map (fun p => ⟨_,p.val.plan,p.property.1⟩),r.2)

def Supplier.Registered (s : Supplier) :=
  ∀ a b c, 0 < a → 0 < c →
    let p := frozenOffer s.data.frozen s.rate a b c
    p.1 = s.offer a b c ∧ p.2 ≤ s.data.bill a c

theorem Supplier.registered (s : Supplier) : s.Registered := by
  intro a b c ha hc
  unfold frozenOffer
  rw [fromRows_eq,s.data.frozen_eq]
  constructor
  · simp only [s.data.paid_eq,Supplier.offer]
  · simp only [Cascade.Compile.Machine.bill,ha,hc,and_self,↓reduceIte]
    exact (s.data.paid_bound ..).trans (by
      unfold Cascade.Compile.Machine.fees
      omega)

end ThinMatmul.WordRAM
