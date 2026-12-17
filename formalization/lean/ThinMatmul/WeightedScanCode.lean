import ThinMatmul.WeightedScanScores

/-!
# Packet sizes for general weighted scans

The number of required starts is the smallest k with dγ ≤ kR.
Take D = ceil(2304d/k). This avoids any rationality assumption on γ/R
and yields the bound Dγ ≤ 2305R.
-/

namespace ThinMatmul.WeightedScan
open Lean.Grind Std ThinMatmul.PacketRecovery ThinMatmul.ScanCost
attribute [local instance] Semiring.natCast
universe u v
variable {I : Type} {A : Type v} [CommRing A]
variable [LE A] [LT A] [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A]
variable {K : Type u} [CommRing K] {γ R : A} {d k : Nat}

private theorem first (p : Nat → Prop) (hd : p d) :
    ∃ k, p k ∧ ∀ n, p n → k ≤ n := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases t : ∃ n < d, p n
    · obtain ⟨n,hn,h⟩ := t
      exact ih n hn h
    · exact ⟨d,hd,fun n h => Nat.le_of_not_gt fun lt => t ⟨n,lt,h⟩⟩

theorem threshold_exists (pos : 0 < γ) (hγ : γ ≤ R) (hd : 0 < d) :
    ∃ k : Nat, 0 < k ∧ k ≤ d ∧ (d:A)*γ ≤ (k:A)*R ∧
      ∀ n : Nat, (d:A)*γ ≤ (n:A)*R → k ≤ n := by
  have pd := OrderedRing.pos_natCast_of_pos (R := A) d hd
  have top := OrderedRing.mul_le_mul_of_nonneg_left hγ (Std.le_of_lt pd)
  obtain ⟨k,ok,minimal⟩ := first (d := d) (fun n => (d:A)*γ ≤ (n:A)*R) top
  refine ⟨k, ?_, minimal _ top, ok, minimal⟩
  have ph := OrderedRing.mul_pos pd pos
  apply Nat.pos_of_ne_zero
  intro e
  rw [e, Semiring.natCast_zero, Semiring.zero_mul] at ok
  grind

theorem packet_size (pos : 0 < γ) (hγ : γ ≤ R) (hk : 0 < k) (fit : k ≤ d)
    (ok : (d:A)*γ ≤ (k:A)*R) :
    let D := cutoff (2304*d) k
    0 < D ∧ 2304*d ≤ D*k ∧ (D:A)*γ ≤ 2305*R := by
  let D := cutoff (2304*d) k
  have ample : 2304*d ≤ D*k := (cutoff_le_iff hk).mp (Nat.le_refl _)
  have sz : D*k ≤ 2304*d + k := Nat.le_trans (Nat.div_mul_le_self _ _) (by omega)
  refine ⟨?_,ample,?_⟩
  · change 0 < D
    apply Nat.pos_of_ne_zero
    intro e
    rw [e, Nat.zero_mul] at ample
    omega
  change (D:A)*γ ≤ 2305*R
  have up := OrderedRing.natCast_le_natCast_of_le (R := A) _ _ sz
  rw [Semiring.natCast_mul, Semiring.natCast_add, Semiring.natCast_mul,
    ← Semiring.ofNat_eq_natCast 2304] at up
  have up' := OrderedRing.mul_le_mul_of_nonneg_right up (Std.le_of_lt pos)
  have pk := OrderedRing.pos_natCast_of_pos (R := A) k hk
  have pγ := OrderedRing.mul_le_mul_of_nonneg_left hγ (Std.le_of_lt pk)
  apply Classical.byContradiction
  intro bad
  have lt := OrderedRing.mul_lt_mul_of_pos_right (show 2305*R < (D:A)*γ by grind) pk
  grind

structure Code (K : Type u) [CommRing K] (γ R : A) (d : Nat) where
  w : Nat
  D : Nat
  E : Encoder w d D
  C : (Nat → Bool) → Decoder K w d D
  pos : 0 < w
  fit : d ≤ 8*w
  small : w ≤ d
  packet : 0 < D
  size : (D:A)*γ ≤ 2305*R
  cost : E.cost ≤ 96*d
  inverse : ∀ good : Nat → Bool, (d:A)*γ ≤ (((List.range d).countP good : Nat) : A)*R →
    LeftInverse E (C good) good

theorem construct (pos : 0 < γ) (hγ : γ ≤ R) (hd : 0 < d) :
    Nonempty (Code K γ R d) := by
  obtain ⟨k,hk,fit,ok,minimal⟩ := threshold_exists pos hγ hd
  obtain ⟨hp,ample,size⟩ := packet_size pos hγ hk fit ok
  obtain ⟨w,c,sample,hs,hw,ratio,small,_,cost,code,_⟩ :=
    RecursivePacket.packet_code.{u} MarkedRows.graphs hk fit ample
  obtain ⟨C,left⟩ := code (K := K)
  exact ⟨w,_,_,C,hw,ratio,small,hp,size,by omega,fun good hh => left good (minimal _ hh)⟩

theorem Code.row_inverse [DecidableLE A] (c : Code K γ R d) (s : I → A)
    (hR : 0 < R) (cap : ∀ i, s i ≤ R) (x : List I) (len : x.length = d)
    (high : (d:A)*γ ≤ value s x) :
    LeftInverse c.E (c.C (mask s x)) (mask s x) := by
  apply c.inverse
  subst d
  exact coverage s hR cap x high

end ThinMatmul.WeightedScan
