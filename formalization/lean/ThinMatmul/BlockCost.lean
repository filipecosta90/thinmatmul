import ThinMatmul.BlockProgram

/-!
Finite work and product estimates for Section 3. The inverse relative error
is controlled by the positive integer r. All costs concern the same lists
and networks as in Seed.execute. There are no logarithms in these estimates.
-/
namespace ThinMatmul.PowerFormula
open ThinMatmul.ScanCost
universe u
variable {I J R T O : Type} {K : Type u} {n v : Nat}

theorem pool_round {g m h r : Nat} (hr : 0 < r) (rh : r ≤ h)
    (hg : g*h ≤ m*(h+1)) : g*r ≤ m*(r+1) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.lt_of_lt_of_le hr rh)
  have := Nat.mul_le_mul_right r hg
  have := Nat.mul_le_mul_left m rh
  grind

theorem calls_bound {p g R v m r s : Nat} (rv : s*r ≤ v) (hv : 0 < v)
    (hg : g*r ≤ m*(r+1)) (hR : R ≤ m*s) (h : p*v ≤ g*v + R) :
    p*r ≤ m*(r+2) := by
  apply Nat.le_of_mul_le_mul_right _ hv
  have h1 := Nat.mul_le_mul_right r h
  have h2 := Nat.mul_le_mul_right v hg
  have h3 := Nat.mul_le_mul_right r hR
  have h4 := Nat.mul_le_mul_left m rv
  grind

theorem rank_bound {p P n m r c : Nat} (hr : 0 < r)
    (h : p*r ≤ m*(r+2)) (hp : P*r ≤ n*n*(r+c)) :
    p*P*r ≤ (m*(n*n)) * (r + (3*c+2)) := by
  apply Nat.le_of_mul_le_mul_right _ hr
  have h1 := Nat.mul_le_mul h hp
  have h2 := Nat.mul_le_mul_left (m*(n*n)*2*c) (show 1 ≤ r from hr)
  grind

theorem bounded_calls {p m r : Nat} (hr : 0 < r)
    (h : p*r ≤ m*(r+2)) : p ≤ 3*m := by
  apply Nat.le_of_mul_le_mul_right _ hr
  have := Nat.mul_le_mul_left m (show r+2 ≤ 3*r by omega)
  grind

namespace Seed
variable (S : Seed K I J R T O) [Lean.Grind.CommRing K] {mode : Mode} (P : Kernel K n v mode) (a b d : Nat)

def terms := S.wires.length^d * S.N.inputs.size ^ (cutoff (a*d) b - 1)

/-- Conditions on one finite formula and an integer error parameter.
The assumption on terms is the numerical inequality in the paragraph
on which forms to compute, before grouping. -/
structure Budget (n v r L : Nat) : Prop where
  ha : 0 < a
  hab : a ≤ b
  hm : 0 < S.N.inputs.size
  ordinary : S.N.outputs.entries.countP (fun x => !S.mark x) = S.N.inputs.size
  gap : 16^b * (S.N.outputs.entries.countP S.mark)^a ≤ S.N.inputs.size^a
  base : S.N.cost ≤ S.N.inputs.size * L
  positive : 0 < L
  right : S.inputs.length ≤ S.wires.length
  output : S.outputs.length ≤ S.wires.length
  depth : 0 < d
  dr : d ≤ r
  power : r ≤ 8^d
  panel : r*r ≤ v
  small : r*r ≤ n
  expansion : ∃ s, S.terms a b d ≤ S.N.inputs.size^d * s ∧ s*r ≤ v ∧ s*r ≤ n

variable [DecidableEq I] [DecidableEq R]

def calls (v : Nat) :=
  (Group.panels Prod.snd (S.requests a b d) (S.pool a b d) v).length

def products := S.calls a b d v * P.products

/-- Reading a coordinate and grouping it have zero arithmetic cost.
Each request charges n scalar multiplications and n additions. -/
def vectors (n : Nat) := n * (DigitMap.cost S.wires S.inputs d +
  DigitMap.cost S.outputs S.wires d + 2 * (S.requests a b d).length)

def work (scanCost : Nat) := scanCost + S.calls a b d v * P.work + S.vectors a b d n

variable {r L : Nat} (h : S.Budget a b d n v r L)
include h

omit [Lean.Grind.CommRing K] in
theorem calls_le :
    S.calls a b d v * r ≤ S.N.inputs.size^d * (r+2) := by
  have pool := S.pool_size h.ha (Nat.lt_of_lt_of_le h.ha h.hab) h.ordinary h.gap d
  obtain ⟨s,hs,hv,_⟩ := h.expansion
  have hr := Nat.lt_of_lt_of_le h.depth h.dr
  exact calls_bound hv (Nat.lt_of_lt_of_le (Nat.mul_pos hr hr) h.panel)
    (pool_round (Nat.lt_of_lt_of_le h.depth h.dr) h.power pool)
    (Nat.le_trans (S.requests_size h.hm a b d) hs)
    (Group.grouping Prod.snd _ _ (S.pool_distinct a b d) v)

theorem products_le {c : Nat} (hp : P.products * r ≤ n*n*(r+c)) :
    S.products P a b d * r ≤ S.N.inputs.size^d * (n*n) * (r+(3*c+2)) :=
  rank_bound (Nat.lt_of_lt_of_le h.depth h.dr) (S.calls_le a b d h) hp

omit [DecidableEq I] [DecidableEq R] in
omit [Lean.Grind.CommRing K] in
theorem vectors_le :
    S.vectors a b d n ≤ (4*S.wires.length+2) * (S.N.inputs.size^d * (n*n)) := by
  have right := DigitMap.cost_bound S.wires S.inputs (Nat.le_refl _) h.right d
  have out := DigitMap.cost_bound S.outputs S.wires h.output (Nat.le_refl _) d
  obtain ⟨s,hs,_,hn⟩ := h.expansion
  have requests := Nat.le_trans (S.requests_size h.hm a b d) hs
  have wire : S.wires.length^d ≤ S.N.inputs.size^d*s :=
    Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos h.hm)) hs
  have V : d * S.wires.length^d ≤ S.N.inputs.size^d * n := by
    calc
      _ ≤ r * (S.N.inputs.size^d*s) := Nat.mul_le_mul h.dr wire
      _ = S.N.inputs.size^d * (s*r) := by grind
      _ ≤ _ := Nat.mul_le_mul_left _ hn
  have R : (S.requests a b d).length ≤ S.N.inputs.size^d * n :=
    Nat.le_trans requests (Nat.mul_le_mul_left _ (Nat.le_trans
      (Nat.le_mul_of_pos_right _ (Nat.lt_of_lt_of_le h.depth h.dr)) hn))
  have U := Nat.mul_le_mul h.right V
  have W := Nat.mul_le_mul_left S.wires.length V
  unfold vectors
  apply Nat.le_trans (Nat.mul_le_mul_left n
    (Nat.add_le_add (Nat.add_le_add right out) (Nat.mul_le_mul_left 2 R)))
  have more := Nat.mul_le_mul_left (2*n) U
  have more' := Nat.mul_le_mul_left (2*n) W
  grind

theorem work_le {c s scanCost : Nat} (hp : P.work ≤ c*(n*n))
    (hc : scanCost ≤ s * (S.N.inputs.size^d * (n*n))) :
    S.work P a b d scanCost ≤ (s + 3*c + 4*S.wires.length + 2) *
      (S.N.inputs.size^d * (n*n)) := by
  have panel := Nat.mul_le_mul
    (bounded_calls (Nat.lt_of_lt_of_le h.depth h.dr) (S.calls_le a b d h)) hp
  have vec := S.vectors_le a b d h
  unfold work
  grind
end Seed
end ThinMatmul.PowerFormula
