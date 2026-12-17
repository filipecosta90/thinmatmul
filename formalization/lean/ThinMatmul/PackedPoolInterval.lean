import ThinMatmul.PackedPoolBinary
import ThinMatmul.PackedPoolReserve
import ThinMatmul.Dyadic

/-!
# Exchange losses on a dyadic interval

A first or second move has at most 2b₀ possible splits on the
chosen pair, with skips permitted. Both tilted exchange probabilities
are at most 1/u, so rounding the counts down charges at most 4b₀
exchanges in the whole interval.
-/
namespace ThinMatmul.PackedPool
open ThinMatmul.Dyadic
variable {b₀ u a c s k l : Nat}

abbrev Choice := List (Option Bool)

def Rate (u : Nat) (w : Choice) := u * w.count (some true) ≤ w.length

/-- For f = a/c, the actual exchange probabilities are
(c−a)/(cu−a) and a/(cu). -/
theorem rounded_rate (hu : 2 ≤ u) (ha : a ≤ c) (hc : 0 < c) (s : Nat) :
    u * (s*(c-a)/(c*u-a)) ≤ s ∧ u * (s*a/(c*u)) ≤ s := by
  constructor
  · have pos : 0 < c*u-a := by
      have := Nat.mul_le_mul_left c hu
      omega
    have rate : u*(c-a) ≤ c*u-a := by
      rw [Nat.mul_sub,Nat.mul_comm u c]
      have := Nat.le_mul_of_pos_left a (show 0 < u by omega)
      omega
    apply Nat.le_of_mul_le_mul_right _ pos
    rw [Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ rate
  · apply Nat.le_of_mul_le_mul_right _ hc
    rw [Nat.mul_right_comm,Nat.mul_comm u c,Nat.mul_comm (c*u)]
    exact Nat.le_trans (Nat.div_mul_le_self _ _) (Nat.mul_le_mul_left s ha)

theorem Rate.append {w v : Choice} (h : Rate u w) (g : Rate u v) : Rate u (w++v) := by
  rw [Rate,List.count_append,List.length_append,Nat.mul_add]
  exact Nat.add_le_add h g

theorem Rate.concat (ws : List Choice) (ok : ∀ w ∈ ws, Rate u w) : Rate u ws.flatten := by
  induction ws with
  | nil => simp [Rate]
  | cons w ws ih =>
    exact (ok w List.mem_cons_self).append (ih fun x hx => ok _ (List.mem_cons_of_mem _ hx))

theorem batch_exchanges (p : Nat) (w : Choice) :
    exchanges (batch p w) = w.count (some true) := by
  rw [exchanges,batch,List.countP_map,List.count_eq_countP]; rfl

theorem exchanges_append (x y : History) : exchanges (x++y) = exchanges x + exchanges y :=
  List.countP_append

theorem Valid.join {x y : History} (hx : Valid x) (hy : Valid y) : Valid (x++y) := by
  intro z hz
  exact (List.mem_append.mp hz).elim (hx z) (hy z)

theorem Small.join {x y : History} (hx : Small k x) (hy : Small k y) : Small k (x++y) := by
  intro z hz
  exact (List.mem_append.mp hz).elim (hx z) (hy z)

def Trace (b₀ : Nat) (w : Pair → Bool → Choice) : Prop :=
  ∀ q, q.Valid → ∀ i, (w q i).length ≤ 2*b₀ ∧ Rate q.u (w q i)

def pairHistory (w : Pair → Bool → Choice) (q : Pair) : History :=
  batch (2*q.u-1) (w q false) ++ batch (2*q.u-2) (w q true)

def intervalHistory (w : Pair → Bool → Choice) (l b : Nat) : History :=
  (band (visits b l) (stride b l) (visits b l)).flatMap (pairHistory w)

variable {w : Pair → Bool → Choice}

theorem pair_stats (trace : Trace b₀ w) {q : Pair} (hv : q.Valid)
    (lo : u ≤ q.u) (hi : q.u ≤ 2*2^l) :
    Valid (pairHistory w q) ∧ Small (l+2) (pairHistory w q) ∧
    (pairHistory w q).length ≤ 4*b₀ ∧ u*exchanges (pairHistory w q) ≤ 4*b₀ := by
  obtain ⟨h₁,r₁⟩ := trace q hv false
  obtain ⟨h₂,r₂⟩ := trace q hv true
  have top : 2*q.u ≤ 2^(l+2) := by rw [Nat.pow_add]; omega
  have bottom := hv.1
  refine ⟨?_,?_,?_,?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha <;>
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp ha <;> dsimp <;> omega
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha <;>
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp ha <;> dsimp <;> omega
  · rw [pairHistory,List.length_append,batch,batch,List.length_map,List.length_map]
    omega
  · rw [pairHistory,exchanges_append,batch_exchanges,batch_exchanges]
    apply Nat.le_trans (Nat.mul_le_mul_right _ lo)
    rw [Nat.mul_add]
    unfold Rate at *
    omega

theorem interval_stats (trace : Trace b₀ w) (l b : Nat) :
    Valid (intervalHistory w l b) ∧ Small (l+2) (intervalHistory w l b) ∧
    (intervalHistory w l b).length ≤ 4*b₀*2^l ∧ exchanges (intervalHistory w l b) ≤ 4*b₀ := by
  let u := visits b l
  have pos : 0 < u := visits_pos _ _
  have bound : u ≤ 2^l := Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _)
  let qs := band u (stride b l) u
  have per (q : Pair) (hq : q ∈ qs) :
      Valid (pairHistory w q) ∧ Small (l+2) (pairHistory w q) ∧
      (pairHistory w q).length ≤ 4*b₀ ∧ u*exchanges (pairHistory w q) ≤ 4*b₀ := by
    obtain ⟨lo,hi,h⟩ := band_range hq
    have : 0 < q.h := h.symm ▸ stride_pos b l
    exact pair_stats trace ⟨by omega,this⟩ (by omega) (by omega)
  have bounds : (qs.flatMap (pairHistory w)).length ≤ 4*b₀*qs.length ∧
      u*exchanges (qs.flatMap (pairHistory w)) ≤ 4*b₀*qs.length := by
    clear_value qs
    induction qs with
    | nil => simp [exchanges]
    | cons q qs ih =>
      obtain ⟨h₁,h₂⟩ := ih fun x hx => per _ (List.mem_cons_of_mem _ hx)
      obtain ⟨_,_,a,c⟩ := per q List.mem_cons_self
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ (4*b₀),
        exchanges_append,Nat.mul_add]
      omega
  rw [show qs.length = u from band_length ..] at bounds
  refine ⟨?_,?_,Nat.le_trans bounds.1 (Nat.mul_le_mul_left _ bound),?_⟩
  · intro a ha
    obtain ⟨q,hq,mem⟩ := List.mem_flatMap.mp ha
    exact (per q hq).1 a mem
  · intro a ha
    obtain ⟨q,hq,mem⟩ := List.mem_flatMap.mp ha
    exact (per q hq).2.1 a mem
  · exact Nat.le_of_mul_le_mul_left (Nat.le_trans bounds.2
      (Nat.le_of_eq (Nat.mul_comm _ _))) pos

end ThinMatmul.PackedPool
