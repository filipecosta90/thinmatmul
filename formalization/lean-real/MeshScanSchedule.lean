import MeshScanClock

/-! Pay one setup even for a suffix rejected by the outer interpreter.
This includes the alternative of visiting the entire direction and
reserve catalog. Array matching itself is in the per-itinerary meter. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5400
namespace ThinMatmul.Aspect.Mesh
open Scale Straight WordRAM ShortListScale
open Population (ell r)
variable {n d M a b c : ℕ} {ad : Filtered 150001}

set_option exponentiation.threshold 2048
namespace Clocks
open Splits (pairs)
open Splits.Mesh (Guard candidates Code PriceCode)
open Splits.Mesh.Generate
open GuardCost (Sized lane)
variable {B K i j : ℕ}

def panel (n d : ℕ) :=
  3 * (4*d+1) * ((pairs n).length+1) * (64*(pairs n).length+128)

def walk (n d : ℕ) (x : Code n × PriceCode n d) :=
  (look n x.1).2 + panel n d

def checks (a b c n d : ℕ) :=
  let all := enumerate n d
  (plan n).2 + (choose a b c n).2 + all.2 + (all.1.map (walk n d)).sum

def charge (a b c n d : ℕ) :=
  checks a b c n d * (lane (n*d)+1)^4

private theorem limit (h : Guard a b c n d) :
    (plan n).2 ≤ (n*d+2)^24 ∧
    (choose a b c n).2 ≤ (n*d+2)^24 ∧
    ∀ j, walk n d j ≤ (n*d+2)^24 := by
  obtain ⟨l,v,y⟩ := active h
  have hn : n ≤ n*d := Nat.le_mul_of_pos_right _ y
  have hd : d ≤ n*d := Nat.le_mul_of_pos_left _ (by have := h.big; omega)
  have X : Sized (n*d) 1 n := by simp [Sized];omega
  have Y : Sized (n*d) 1 d := by simp [Sized];omega
  have Z : Sized (n*d) 1 (pairs n).length := by simp [Sized];omega
  have one : Sized (n*d) 1 1 := GuardCost.fixed (by decide)
  have c₂ : Sized (n*d) 2 3 := GuardCost.fixed (by decide)
  have c₃ : Sized (n*d) 2 4 := GuardCost.fixed (by decide)
  have c₄ : Sized (n*d) 4 10 := GuardCost.fixed (by decide)
  have c₆ : Sized (n*d) 6 42 := GuardCost.fixed (by decide)
  have c₇ : Sized (n*d) 6 64 := GuardCost.fixed (by decide)
  have c₈ : Sized (n*d) 7 72 := GuardCost.fixed (by decide)
  have c₉ : Sized (n*d) 7 128 := GuardCost.fixed (by decide)
  have p := (c₆.times (X.plus one)).times ((Z.plus X).plus (one.more (by decide : 1 ≤ 1+1)))
  have r := (c₃.more (by decide : 2 ≤ 7+1)).plus (c₈.times Z)
  have terms := c₂.times ((c₃.times Y).plus (one.more (by decide : 1 ≤ 2+1)))
  have pay := (terms.times (Z.plus one)).times ((c₇.times Z).plus c₉)
  rw [(choose_eq a b c n).2]
  refine ⟨(plan_cost n).trans (p.more (by decide)),r.more (by decide),?_⟩
  intro j
  have d₀ := Z.times ((c₄.times Z).plus (c₂.more (by decide : 2 ≤ 4+1)))
  have d₁ := (one.more (by decide : 1 ≤ 1+(4+1+1))).plus d₀
  have cost : Sized (n*d) 23 (look n j.1).2 :=
    le_trans (look_eq n j.1).2 (d₁.more (by decide))
  have pp : Sized (n*d) 23 (panel n d) := pay.more (by decide)
  exact cost.plus pp

private theorem total {X : Type} (f : X → ℕ) (l : List X) (cap : ∀ j, f j ≤ K) :
    (l.map f).sum ≤ l.length*K := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm (f j)]
    exact Nat.add_le_add ih (cap j)

theorem sufficient (h : Guard a b c n d) :
    charge a b c n d ≤ reserveOps n d := by
  have count := Splits.Mesh.candidate_count (active h).2.1 h.many
  obtain ⟨p,q,r⟩ := limit h
  let L := 2^(83*d)
  let T := (n*d+2)^24
  have base : 0 < L := Nat.pow_pos (by decide)
  have low : 256 ≤ T := (show 256≤2^24 by decide).trans
    (Nat.pow_le_pow_left (by omega) _)
  have one := Nat.le_mul_of_pos_left T base
  have data : (enumerate n d).2 ≤ L*T :=
    (enumerate_cost n d).trans ((Nat.mul_le_mul low count).trans_eq (mul_comm T L))
  have all := total (walk n d) (candidates n d) r
  have four : checks a b c n d ≤ L*T*4 := by
    simp only [checks,enumerate_eq]
    have e := all.trans (Nat.mul_le_mul_right T count)
    change _ ≤ L*T*4
    change _ ≤ L*T at e
    change _ ≤ T at p q
    omega
  have u : Sized (n*d) 120 (lane (n*d)) := le_rfl
  have v : Sized (n*d) 120 1 := GuardCost.fixed (by decide)
  have w : Sized (n*d) 2 4 := GuardCost.fixed (by decide)
  have k : Sized (n*d) 24 T := le_rfl
  have upper : Sized (n*d) 1000 (T * 4 * (lane (n*d)+1)^4) :=
    ((k.times w).times ((u.plus v).power 4)).more (by decide)
  exact (Nat.mul_le_mul_right _ four).trans
    (by rw [mul_assoc L T 4, mul_assoc L]; exact Nat.mul_le_mul_left L upper)

theorem allocated {A : ℕ} {s : Size} (m : Meter 150001 (@Issued)) (g : Itinerary s 150001 A n d)
    (z : Issued g) (hn : 513 ≤ n) (hd : Φ n ≤ d) (h : Guard a b c n d) :
    m.localBill g z hn hd + (n*d+2)^24 + (Counters.replay g).charge +
      charge a b c n d ≤ setupBill m g z hn hd :=
  Nat.add_le_add_left (sufficient h) _

end Clocks

end ThinMatmul.Aspect.Mesh
