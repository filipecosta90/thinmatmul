import TiltFactoryBalance

/-! Generate the dyadic keys. The bounds below charge every doubling,
every band item, and copying the previously generated list at append. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 4300
namespace ThinMatmul.BudgetTransfer.Flat.Tilt.Balance
open ThinMatmul.Dyadic (Pair band visits stride schedule level)
open Sweep.Trial (unitCost product product_size)
open Cascade.Compile (Poly)
variable {n N k j l A B : ℕ}

theorem unit_mono (h : A ≤ B) : unitCost A ≤ unitCost B := by unfold unitCost;gcongr
theorem unit_poly {f : ℕ → ℕ} (h : Poly f) : Poly (fun x => unitCost (f x)) :=
  let c := Poly.constant
  let a := h.add (c 2)
  (c 32).mul (((a.mul a).add h).add (c 2))

theorem level_le (hn : 2 ≤ n) : level n ≤ n := by
  have e := Nat.log2_le_self (n-1)
  unfold level
  omega

theorem pair_size (p : Pair) (hp : p ∈ schedule l k) : p.u ≤ 2^k ∧ p.h ≤ 2^k := by
  induction k with
  | zero => simp [schedule] at hp
  | succ b ih =>
    rw [schedule,List.mem_append] at hp
    rw [pow_succ]
    rcases hp with h|h
    · obtain ⟨_,_⟩ := ih h;omega
    · obtain ⟨_,a,c⟩ := Dyadic.band_range h
      have v : visits b l ≤ 2^b := Nat.pow_le_pow_right (by decide) (Nat.min_le_left ..)
      have u : stride b l ≤ 2^b := Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
      omega

def doubles : ℕ → ℕ × ℕ
  | 0 => (1,4)
  | i+1 =>
    let z := doubles i
    ((product z.1 2).length,z.2+unitCost (z.1+2))

theorem doubles_eq (n : ℕ) : (doubles n).1 = 2^n := by
  induction n with
  | zero => rfl
  | succ i ih => simp only [doubles,product_size,ih,pow_succ]

theorem doubles_le (lim : 2^k ≤ N) :
    (doubles k).2 ≤ 4+k*unitCost (N+2) := by
  induction k with
  | zero => simp [doubles]
  | succ i ih =>
    have low : 2^i ≤ N := (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)).trans lim
    simp only [doubles,doubles_eq,Nat.succ_mul,← Nat.add_assoc]
    exact Nat.add_le_add (ih low) (unit_mono (Nat.add_le_add_right low _))

def calendar (l : ℕ) : ℕ → List Pair × ℕ
  | 0 => ([],4)
  | b+1 =>
    let u := calendar l b
    let v := doubles (min b l)
    let s := doubles (b-min b l)
    (u.1 ++ band v.1 s.1 v.1,u.2+(v.2+s.2+
      (32+8*v.1+4*u.1.length)*unitCost (l+b+2*v.1+s.1+4)))

theorem calendar_eq (l k : ℕ) : (calendar l k).1 = schedule l k := by
  induction k with
  | zero => rfl
  | succ b ih =>
    simp only [calendar,ih,doubles_eq,schedule,visits,stride]

def dayLimit (N : ℕ) :=
  (4+N*unitCost (N+2)) + (4+N*unitCost (N+2)) +
    (32+8*N+4*(N*N))*unitCost (N+N+2*N+N+4)

theorem calendar_le (kn : 2^k ≤ N) (ln : 2^l ≤ N) :
    (calendar l k).2 ≤ 4+k*dayLimit N := by
  induction k with
  | zero => simp [calendar]
  | succ b ih =>
    have le : 2^b ≤ N := (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)).trans kn
    have small := Nat.lt_two_pow_self.le.trans le
    have h := Nat.lt_two_pow_self.le.trans ln
    have v : 2^(min b l) ≤ N := (Nat.pow_le_pow_right (by decide) (Nat.min_le_left ..)).trans le
    have s : 2^(b-min b l) ≤ N := (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)).trans le
    have cells := (Dyadic.steps l b).trans (Nat.mul_le_mul small ln)
    rw [calendar,Nat.succ_mul b,← Nat.add_assoc 4 (b*dayLimit N)]
    refine Nat.add_le_add (ih le) ?_
    dsimp only [dayLimit]
    simp only [doubles_eq,calendar_eq]
    refine Nat.add_le_add (Nat.add_le_add
      ((doubles_le v).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ((Nat.min_le_left ..).trans small)) _))
      ((doubles_le s).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ((Nat.sub_le ..).trans small)) _))) ?_
    apply Nat.mul_le_mul
    · gcongr
    · apply unit_mono
      gcongr

theorem day_poly {f : ℕ → ℕ} (h : Poly f) : Poly (fun x => dayLimit (f x)) :=
  let c := Poly.constant
  let r := (c 4).add (h.mul (unit_poly (h.add (c 2))))
  let length := ((c 32).add ((c 8).mul h)).add ((c 4).mul (h.mul h))
  (r.add r).add (length.mul (unit_poly ((((h.add h).add ((c 2).mul h)).add h).add (c 4))))

end ThinMatmul.BudgetTransfer.Flat.Tilt.Balance
