import RamFlatSchedule

/-! Size of every intermediate program, including those before the
last crop. A fixed number of substitutions preserves a polynomial in
the expanded source length. -/
namespace ThinMatmul.WordRAM.Flat
open Straight
open GroupedCopies (Target)
open IntegralList (ListForm)
open GroupedRect.Combine (Batch)
open ScanCost (cutoff cutoff_le_iff)
variable {I x y k r e a b c d u v N M : ℕ}

local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (Copy I x y))

def growth : ℕ := 1000000000000

theorem listing_cost {X Y : Type} (P : Transpose.Network Int X Y) :
    P.cost ≤ (freeze P).size := by
  have h : ∀ xs : List (Transpose.Gate Int P.Reg), (xs.map Transpose.Gate.cost).sum ≤ xs.length := by
    intro xs
    induction xs with
    | nil => simp
    | cons g xs ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons]
      cases g <;> simp only [Transpose.Gate.cost] <;> omega
  rw [frozen_size,Transpose.Network.cost]
  have := h P.gates
  omega

theorem group_cap {p m s g t : ℕ} (ht : 0 < t) (hi : 0 < I) (hp : p ≤ m)
    (_one : 1 ≤ s) (hx : x ≤ s) (hy : y ≤ s) (he : e ≤ s) (hr : r ≤ s)
    (h : g*t ≤ (p*(x*y) + cutoff p I * e)*t + cutoff p I*r) :
    g ≤ 3*m*s^2 := by
  have z : cutoff p I ≤ m := (cutoff_le_iff hi).mpr (hp.trans (Nat.le_mul_of_pos_right _ hi))
  have le : g ≤ p*(x*y) + cutoff p I * e + cutoff p I*r := by
    apply Nat.le_of_mul_le_mul_right _ ht
    rw [add_mul]
    exact h.trans (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ ht) _)
  have a := Nat.mul_le_mul hp (Nat.mul_le_mul hx hy)
  have b := Nat.mul_le_mul z he
  have c := Nat.mul_le_mul z hr
  have u := Nat.mul_le_mul_left m (Nat.le_self_pow (by decide : 2 ≠ 0) s)
  rw [← sq] at a
  rw [mul_assoc 3]
  omega

theorem scalar_bill {s g m f z h w p : ℕ} (one : 1 ≤ s)
    (groups : g ≤ 3*m*s^2) (pan : p ≤ m)
    (hu : u ≤ s) (hv : v ≤ s) (hx : x ≤ s) (hy : y ≤ s) (hk : k ≤ s)
    (hf : f ≤ s) (hz : z ≤ s) (hh : h ≤ s)
    (bill : w ≤ g*(100000000000*u*v) +
      (u*v*(x*y)*m + v*(y*k)*m + u*(x*k)*m) + p*(f + v*z + u*h)) :
    w ≤ growth*s^4*m := by
  have generous : w ≤ 3*m*s^2*(100000000000*s*s) +
      (s*s*(s*s)*m + s*(s*s)*m + s*(s*s)*m) + m*(s + s*s + s*s) := by
    apply bill.trans
    gcongr
  have pow (j : ℕ) (le : j ≤ 4) := Nat.mul_le_mul_right m (Nat.pow_le_pow_right one le)
  unfold growth
  nlinarith only [generous,pow 1 (by decide),pow 2 (by decide),pow 3 (by decide),
    Nat.zero_le (s^4*m)]

set_option exponentiation.threshold 262144
set_option maxHeartbeats 500000 in
theorem plug_bill (p : Output a b c)
    (F : ListForm Int (Target I x y k) r e) (B : Batch F u v)
    (ok : F.multiple id 1) (first : IntegerGates.Plain B.first.gates)
    (right : IntegerGates.Plain B.right.gates) (out : IntegerGates.Plain B.decode.gates)
    (hi : 0<I) (hx : 0<x) (hk : 0<k) (hu : 0<u) (hv : 0<v)
    (rows : N≤a*x*u) (inner : M≤b*y*v) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    (p.next F B ok first right out hi hx hk hu hv rows inner ha hb hc).P.work ≤
      growth*(frame F B).size^4*p.P.work := by
  let _ := p.eq
  have pos := positive p.P p.ok ha hb hc
  obtain ⟨_,g,cap,_,bill⟩ :=
    plug_spec p.P p.ok pos F ok B first right out hi hx hk hu hv rows inner le_rfl
  have small : p.P.products ≤ p.P.work := by unfold Bilinear.work;omega
  have z := listing_cost B.first
  have w := listing_cost B.right
  have b' := listing_cost B.decode
  let s := (frame F B).size
  have one : 1 ≤ s := by unfold s Frame.size;omega
  have count := group_cap (x:=x) (y:=y) (e:=e) (r:=r) (span_spec hu hv).1 hi small one
    (by unfold s Frame.size;omega) (by unfold s Frame.size;omega)
    (by unfold s Frame.size;omega) (by unfold s Frame.size;omega) cap
  have bound : cutoff p.P.products I ≤ p.P.work :=
    (cutoff_le_iff hi).mpr (small.trans (Nat.le_mul_of_pos_right _ hi))
  apply scalar_bill one count bound _ _ _ _ _ _ _ _ bill
  all_goals unfold s Frame.size frame; dsimp only; omega

def envelope (d s : ℕ) := growth^d*(s+1)^(4*d+2)*10

theorem envelope_mono (d : ℕ) {s m : ℕ} (le : s ≤ m) : envelope d s ≤ envelope d m := by
  unfold envelope;gcongr

theorem envelope_step (d : ℕ) {s m : ℕ} (le : s ≤ m) :
    growth*m^4*envelope d s ≤ envelope (d+1) m := by
  refine (Nat.mul_le_mul (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.le_succ m) 4)) (envelope_mono d le)).trans ?_
  rw [envelope,envelope,show 4*(d+1)+2=4+(4*d+2) by omega,pow_add (m+1) 4,pow_succ growth]
  rw [Nat.succ_eq_add_one]
  exact le_of_eq (by ring)

theorem expanded (s : Script a b c d) :
    s.emit.P.work ≤ envelope d (extract s).size := by
  induction s with
  | vector a b =>
    have w := (Script.vector_spec a b).2
    apply w.trans
    rw [extract,Archive.size,envelope]
    simp only [pow_zero,one_mul,mul_zero,zero_add]
    nlinarith [Nat.zero_le a,Nat.zero_le b]
  | stage prev F B ok left right out hi hx hk hu hv rows inner ha hb hc ih =>
    rw [Script.emit,extract,Archive.size]
    apply (plug_bill prev.emit F B ok left right out hi hx hk hu hv rows inner ha hb hc).trans
    apply le_trans _ (envelope_step _ (s:=(extract prev).size) (Nat.le_add_left ..))
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 4)) ih

end ThinMatmul.WordRAM.Flat
