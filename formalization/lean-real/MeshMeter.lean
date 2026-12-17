import MeshScript

/-! The charge of a replay includes every named output query and
wire comparison. A site budget allows full list scans and copying of
each local address from its predecessor and its simultaneous array.
An extra factor covers enumeration of recipes on all three scales. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5200
set_option cleanup.letToHave false
namespace ThinMatmul.Aspect.Mesh
open Scale Straight WordRAM ShortListScale
variable {a b c d e f i j k n C B : ℕ} {s : Size} {ad : Filtered C}

def fuel (C n d : ℕ) := resources C n d * expense d^20

structure Meter (C : ℕ) (ad : Filtered C) where
  degree : ℕ
  localBill : ∀ {z : Size} {A n d : ℕ} (u : Itinerary z C A n d),
    ad u → 513 ≤ n → Φ n ≤ d → ℕ
  bound : ∀ {z : Size} {A n d : ℕ} (u : Itinerary z C A n d)
    (h : ad u) (hn : 513 ≤ n) (hd : Φ n ≤ d),
    localBill u h hn hd + (n*d+2)^24 ≤ (fuel C n d+2)^degree

def Built.record (u : Built a b c) (prev : ℕ) :=
  let m := 1 + max prev u.P.work
  u.toNamed.charge (64*m^4) (64*m^4)

namespace Script
variable (M : Meter C ad)

def candidates : {a b c : ℕ} → Script C ad a b c → ℕ
  | _,_,_, .direct _ _ _ => 1
  | _,_,_, .tile w _ _ _ _ _ => w.candidates
  | _,_,_, @Script.batch _ _ _ _ _ _ d _ _ w _ _ _ _ _ _ _ => w.candidates*2^(83*d)
  | _,_,_, .orient w _ => w.candidates

attribute [local csimp] Engine.seed_eq Engine.amount_eq Engine.stretch_eq

def visits : {a b c : ℕ} → Script C ad a b c → ℕ
  | _,_,_, .direct a b c => (Built.direct a b c).record 0
  | _,_,_, .tile w hd hf x y z =>
    w.visits + (w.run.tile hd hf x y z).record w.run.P.work
  | _,_,_, @Script.batch _ _ _ _ _ n d _ _ w ha hb hc u ok hn hd =>
    w.visits + (M.localBill u ok hn hd + (n*d+2)^24) +
      (w.run.batch ha hb hc u hn hd).record (max w.run.P.work (fuel C n d))
  | _,_,_, .orient w p => w.visits + (w.run.orient p).record w.run.P.work

def fee (w : Script C ad a b c) := w.candidates * w.visits M

end Script

noncomputable section
def limit (k : ℕ) (w : ℝ) := (2:ℝ)^((w+2)*(k+20:ℝ))
variable {x y w : ℝ}

theorem limit_mono (h : x ≤ y) : limit k x ≤ limit k y :=
  exp_mono (mul_le_mul_of_nonneg_right (add_le_add_left h _) (by positivity))

theorem limit_add (x : ℝ) : limit k x + limit k x ≤ limit k (x+1) := by
  refine (exp_add le_rfl le_rfl).trans (exp_mono ?_)
  linarith [Nat.cast_nonneg (α:=ℝ) k]

theorem limit_nat {m : ℕ} (h : 0 ≤ x) (u : (m:ℝ) ≤ 2^x) :
    (↑((m+2)^k : ℕ) : ℝ) ≤ limit k x := by
  have v := Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) h
  have e : (m:ℝ)+2 ≤ 2^(x+2) := by
    rw [Real.rpow_add (by norm_num : (0:ℝ)<2)]
    norm_num
    linarith
  push_cast
  refine (pow_le_pow_left₀ (by positivity) e k).trans ?_
  rw [←Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  exact exp_mono (by linarith)

theorem Built.small (u : Built a b c) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    u.toNamed.emit.width a b c ≤ u.P.work := by
  rw [Named.width]
  apply max_le le_rfl
  exact (Straight.all_areas u.valid ha hb hc).trans (by unfold Bilinear.work;omega)

theorem Built.record_le (u : Built a b c) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : 0 ≤ x) (uq : (u.P.work:ℝ) ≤ 2^x) (old : (d:ℝ) ≤ 2^x) :
    (u.record d:ℝ) ≤ limit k x := by
  let m := 1 + max d u.P.work
  have sm := u.toNamed.polynomial (D:=1) (G:=64) (s:=m) (k:=4)
    ((u.small ha hb hc).trans (by unfold m;omega)) (by unfold m;omega) le_rfl le_rfl
  have grow : (m:ℝ) ≤ 2^(x+1) := by
    unfold m
    push_cast
    exact exp_add (Real.one_le_rpow (by norm_num) h) (max_le old uq)
  have val : ((Named.price 1 64:ℕ):ℝ) ≤ 2^(20:ℝ) := by norm_num [Named.price]
  apply (Nat.cast_le (α:=ℝ)).mpr sm |>.trans
  rw [Nat.cast_mul,Nat.cast_pow]
  have e := pow_le_pow_left₀ (by positivity) grow (4+3)
  rw [←Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)] at e
  refine (exp_mul (by positivity) val e).trans (exp_mono ?_)
  push_cast
  nlinarith [Nat.cast_nonneg (α:=ℝ) k]

end
end ThinMatmul.Aspect.Mesh
