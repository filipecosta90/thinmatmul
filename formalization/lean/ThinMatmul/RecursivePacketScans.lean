import ThinMatmul.RecursivePacketBridge
import ThinMatmul.Sampler

/-!
# Lemma A.2 and its instantiation for the marked scans

Use the paper's constant 2304. When d < 4 the four repeated copies of
the single symbol fit in every packet, with unused positions padded.
-/

namespace ThinMatmul.RecursivePacket
open Lean.Grind ThinMatmul.PacketRecovery ThinMatmul.PacketPeeling
open ThinMatmul.PacketExpansion ThinMatmul.ScanCost

universe u
variable {a b d D w k : Nat} {K : Type u} [CommRing K]

theorem dyadic (hd : 4 ≤ d) :
    ∃ m : Nat, 0 < 2^m ∧ 4 * 2^m ≤ d ∧ d ≤ 8 * 2^m := by
  let m := (d/4).log2
  have h : 2^m ≤ d/4 := Nat.log2_self_le (by omega)
  have t : d/4 < 2^(m+1) := Nat.lt_log2_self
  rw [Nat.pow_succ] at t
  exact ⟨m, Nat.pow_pos (by decide), by omega, by omega⟩

theorem repeat_sample (hk : 0 < k) (hD : 4 ≤ D) :
    ∃ sample : Nat → List (Fin (4*1)), (∀ p < d, (sample p).length = D) ∧
      Hits sample d k := by
  refine ⟨fun _ => List.finRange (4*1) ++ List.replicate (D-4) 0, ?_, ?_⟩
  · intro _ _
    simp only [List.length_append, List.length_finRange, List.length_replicate]
    omega
  intro ps _ _ len ts _ hlen
  have t : ts.length = 1 := hlen
  cases ps with
  | nil => simp at len; omega
  | cons p ps =>
    cases ts with
    | nil => simp at t
    | cons i ts =>
      exact ⟨p, by simp, i, by simp, List.mem_append.mpr (.inl (List.mem_finRange _))⟩

variable (graphs : ∀ n : Nat, 0 < n → ∃ A : Fin n → List (Fin (2*n)),
  Layer A (List.finRange n) (2*n))

include graphs in
theorem packet_data (hk : 0 < k) (hk' : k ≤ d) (ample : 2304*d ≤ D*k) :
    ∃ (w : Nat) (_ : Code w) (sample : Nat → List (Fin (4*w))),
      (∀ p < d, (sample p).length = D) ∧ Hits sample d k ∧
      0 < w ∧ d ≤ 8*w ∧ w ≤ d := by
  by_cases large : 4 ≤ d
  · obtain ⟨m,hw,fit,ratio⟩ := dyadic large
    obtain ⟨c⟩ := code_exists graphs m
    obtain ⟨sample,hs,hits⟩ := Sampler.exists_sample hw fit hk hk' ample
    exact ⟨_,c,sample,hs,hits,hw,ratio,by omega⟩
  · have hD : 4 ≤ D := Nat.le_of_mul_le_mul_right
      (show 4*k ≤ D*k from Nat.le_trans (by omega) ample) hk
    obtain ⟨sample,hs,hits⟩ := repeat_sample (d := d) hk hD
    exact ⟨1,.one,sample,hs,hits,by decide,by omega,by omega⟩

include graphs in
/-- One circuit universal in the scalar type. Each recovery plan depends
only on the erasure mask. The constants apply to all positive d, including
masks retaining only one packet. -/
theorem packet_code (hk : 0 < k) (hk' : k ≤ d) (ample : 2304*d ≤ D*k) :
    ∃ (w : Nat) (c : Code w) (sample : Nat → List (Fin (4*w)))
      (hs : ∀ p < d, (sample p).length = D),
      0 < w ∧ d ≤ 8*w ∧ w ≤ d ∧ c.additions ≤ 96*w ∧
      (c.sampled sample hs).cost ≤ 96*w ∧
      (∀ {K : Type u} [CommRing K], ∃ C : (Nat → Bool) → Decoder K w d D,
        Threshold (c.sampled sample hs) C k) ∧
      ∀ good : Nat → Bool, k ≤ (List.range d).countP good →
        ∃ (p : Plan w) (pick : Fin (4*w) → Symbol d D), p.cost ≤ 96*w ∧
          ∀ {A : Type u} [AddCommGroup A] (x : Fin w → A) (v : Symbol d D → A),
            (∀ s, good s.1.val = true → v s = c.encode x (position sample hs s)) →
            p.eval (v ∘ pick) = x := by
  have hD : 0 < D := by
    apply Classical.byContradiction; intro h
    have : D = 0 := by omega
    rw [this, Nat.zero_mul] at ample
    omega
  obtain ⟨w,c,sample,hs,hits,hw,ratio,small⟩ := packet_data graphs hk hk' ample
  refine ⟨w,c,sample,hs,hw,ratio,small,c.additions_le,c.sampled_cost sample hs,?_,?_⟩
  · intro K _
    exact c.threshold sample hs (by omega) hD hits
  · exact c.recover_sampled sample hs (by omega) hD hits

theorem marked_parameters (ha : 0 < a) (hab : a ≤ b) (hd : 0 < d) :
    let k := cutoff (a*d) (2*b)
    let D := cutoff (4608*b) a
    0 < k ∧ k ≤ d ∧ 0 < D ∧ D*a ≤ 4609*b ∧ 2304*d ≤ D*k := by
  let k := cutoff (a*d) (2*b)
  let D := cutoff (4608*b) a
  have h : a*d ≤ k*(2*b) := (cutoff_le_iff (by omega : 0 < 2*b)).mp (Nat.le_refl _)
  have u : 4608*b ≤ D*a := (cutoff_le_iff ha).mp (Nat.le_refl _)
  have pos : 0 < k := by
    have p := Nat.mul_pos ha hd
    by_cases z : k = 0
    · rw [z, Nat.zero_mul] at h
      omega
    · omega
  have fit : k ≤ d := by
    apply (cutoff_le_iff (by omega : 0 < 2*b)).mpr
    rw [Nat.mul_comm a]
    exact Nat.mul_le_mul_left _ (by omega)
  have hp : 0 < D := by
    by_cases z : D = 0
    · rw [z, Nat.zero_mul] at u
      omega
    · omega
  have size : D*a ≤ 4609*b := Nat.le_trans (Nat.div_mul_le_self _ _) (by omega)
  refine ⟨pos, fit, hp, size, Nat.le_of_mul_le_mul_right ?_ (by omega : 0 < 2*b)⟩
  calc
    2304*d*(2*b) = (4608*b)*d := by
      rw [Nat.mul_assoc, Nat.mul_left_comm d, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_right_comm]
    _ ≤ (D*a)*d := Nat.mul_le_mul_right _ u
    _ = D*(a*d) := Nat.mul_assoc _ _ _
    _ ≤ D*(k*(2*b)) := Nat.mul_le_mul_left _ h
    _ = D*k*(2*b) := (Nat.mul_assoc _ _ _).symm

include graphs in
theorem marked_code (ha : 0 < a) (hab : a ≤ b) (hd : 0 < d) :
    ∃ (w D : Nat) (E : Encoder w d D) (C : (Nat → Bool) → Decoder K w d D),
      0 < w ∧ d ≤ 8*w ∧ w ≤ d ∧ 0 < D ∧ D*a ≤ 4609*b ∧
      E.cost ≤ 96*d ∧ Threshold E C (cutoff (a*d) (2*b)) := by
  obtain ⟨hk,hk',hD,sz,ample⟩ := marked_parameters ha hab hd
  obtain ⟨w,c,sample,hs,hw,ratio,small,_,cost,code,_⟩ :=
    packet_code.{u} graphs hk hk' ample
  obtain ⟨C,left⟩ := code (K := K)
  exact ⟨w,_,_,C,hw,ratio,small,hD,by omega,by omega,left⟩

end ThinMatmul.RecursivePacket
