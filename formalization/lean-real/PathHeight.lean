import IntegralHeight
import ThinMatmul.StoppedCache

/-!
# Coefficients along stopped paths

A path multiplies at most one coefficient per tensor factor per
layer. The bit bound charges each tower multiplication separately.
Stopping terminates the product and the final activity test can
only leave the coefficient unchanged or replace it by zero.
-/
namespace ThinMatmul.IntegralAlgebra
open WindowPower GradedExpansion Layer StoppedList
open SmoothOrders (orders)
noncomputable section
variable {J S : Type} {m b k r I x y z t P : ℕ}

theorem zero_bits (m b : ℕ) : Height (orders m) 0 (2^b) :=
  Height.zero _ _

theorem one_bits (m b : ℕ) : Height (orders m) 1 (2^b) :=
  Height.weaken (a := 1) (tower_one m) (Nat.one_le_two_pow)

theorem edge_bits (fs : List (Step (E m) S P)) (edge : ∀ f ∈ fs, EdgeBits m b f)
    (j : ℕ) (s : S) (i : Option (Fin P)) :
    Height (orders m) ((base fs).mul j s [i]) (2^b) := by
  change Height (orders m) (((Layer.edge fs j s [i]).getD (s,0)).2) _
  unfold Layer.edge
  cases h : fs[j]? with
  | none => exact zero_bits _ _
  | some f =>
    have hit := edge f (List.mem_of_getElem? h) s
    cases i with
    | none => exact hit _ List.mem_cons_self
    | some i =>
      change Height (orders m) (((f s).extra[i.val]?.getD (s,0)).2) _
      cases e : (f s).extra[i.val]? with
      | none => exact zero_bits _ _
      | some u => exact hit u (List.mem_cons_of_mem _ (List.mem_of_getElem? e))

theorem weight_bits (hm : 0 < m) (size : m ≤ 2^k)
    (fs : List (Step (E m) S P)) (edge : ∀ f ∈ fs, EdgeBits m b f)
    (j t : ℕ) (s : Tuple S t) (e : Move P) (live : allowed (base fs) j t s e) :
    Height (orders m) (weight (base fs) j t s e) (2^(t*(b+2*k))) := by
  induction t generalizing e with
  | zero =>
    cases e with
    | nil => exact one_bits _ _
    | cons => contradiction
  | succ t ih =>
    cases e with
    | nil => contradiction
    | cons i e =>
      have tail := (Bool.and_eq_true_iff.mp live).2
      rw [show (t+1)*(b+2*k) = b+t*(b+2*k)+2*k by ring]
      exact product_bits hm size (edge_bits fs edge j s.1 i) (ih s.2 e tail)

theorem path_bits (hm : 0 < m) (size : m ≤ 2^k)
    (fs : List (Step (E m) S P)) (edge : ∀ f ∈ fs, EdgeBits m b f)
    (stop : ℕ → Tuple S t → Bool) (j : ℕ) (s : Tuple S t)
    (a : Term (E m) (Tuple S t)) (hit : a ∈ (plan (base fs) t stop).expand j s) :
    Height (orders m) a.coeff (2^(j*(t*(b+2*k)+2*k))) := by
  induction j generalizing s a with
  | zero =>
    rw [Plan.expand,List.mem_singleton] at hit
    subst a
    exact one_bits _ _
  | succ j ih =>
    rw [Plan.expand] at hit
    split at hit
    · rw [List.mem_singleton] at hit
      subst a
      exact one_bits _ _
    · obtain ⟨e,he,h⟩ := List.mem_flatMap.mp hit
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
      have head := weight_bits hm size fs edge j t s e (List.mem_filter.mp he).2
      rw [show (j+1)*(t*(b+2*k)+2*k) = t*(b+2*k)+j*(t*(b+2*k)+2*k)+2*k by ring]
      exact product_bits hm size head (ih _ _ hu)


variable (hm : 0 < m) (size : m ≤ 2^k) (a : Unpadded.Layout J S)
  (fs : List (Step (E m) S P)) (bs : List (Band S ℝ))
  (ports : Ports J S (E m) I x y z r t) (n : ℕ) (γ : ℝ)
  (edge : ∀ f ∈ fs, EdgeBits m b f)

include hm size edge

theorem scalar_sharp (j : Fin ((data a fs bs ports n γ).wires fs.length).length) :
    Height (orders m) ((data a fs bs ports n γ).scalar fs.length j)
      (2^(fs.length*(t*(b+2*k)+2*k))) := by
  let F := data a fs bs ports n γ
  let u := (F.wires fs.length).get j
  have hu : u ∈ F.wires fs.length := List.get_mem _ _
  obtain ⟨w,_,hw⟩ := List.mem_flatMap.mp hu
  obtain ⟨v,hv,eq⟩ := List.mem_map.mp hw
  have e : v = u.2 := congrArg Prod.snd eq
  have h := path_bits hm size fs edge (WindowPower.stop bs t γ n)
    fs.length (ports.slot w) v hv
  change Height (orders m) (F.active u.2.depth u.2.slot * u.2.coeff) _
  rw [← e,Data.active]
  split
  · rw [Lean.Grind.Semiring.zero_mul]; exact zero_bits _ _
  · rw [Lean.Grind.Semiring.one_mul]; exact h

theorem scalar_bits (j : Fin ((data a fs bs ports n γ).wires fs.length).length) :
    Height (orders m) ((data a fs bs ports n γ).scalar fs.length j)
      (2^((fs.length+1)*(t+1)*(b+4*k+4))) := by
  apply (scalar_sharp hm size a fs bs ports n γ edge j).weaken
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.mul_assoc (fs.length+1)]
  apply Nat.mul_le_mul (Nat.le_succ _)
  rw [Nat.succ_mul t (b+4*k+4)]
  exact Nat.add_le_add (Nat.mul_le_mul_left t (by omega : b+2*k ≤ b+4*k+4)) (by omega)

end
end ThinMatmul.IntegralAlgebra
