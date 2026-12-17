import StraightEncoder
import ThinMatmul.WeightedScanCode
import ThinMatmul.PanelShared

/-! Generated packet encoders for the two shared-scan interfaces.
The weighted version only needs comparisons of the form dγ ≤ jR. -/
namespace ThinMatmul.Sampler.Greedy
open Lean.Grind Std PacketRecovery ScanCost
attribute [local instance] Semiring.natCast
universe u v
variable {K : Type u} [CommRing K] {d k B : Nat}

def least (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i+1 =>
    let j := least f i
    if f j then j else i+1

theorem least_le (f : Nat → Bool) (n : Nat) : least f n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [least]
    split <;> omega

theorem least_eq (f : Nat → Bool) (h : f k) (min : ∀ n, f n → k ≤ n) (hd : k ≤ d) :
    least f d = k := by
  induction d with
  | zero => rw [least];omega
  | succ d ih =>
    rw [least]
    by_cases r : k ≤ d
    · rw [ih r,ite_eq_left h]
    · have lt := least_le f d
      split
      · rename_i yes
        have := min _ yes
        omega
      · omega

section Weighted
variable {A : Type v} [CommRing A] [LE A] [LT A] [LawfulOrderLT A] [IsLinearOrder A]
  [OrderedRing A] [DecidableLE A] {γ R : A}

def count (γ R : A) (d : Nat) := least (fun j => decide ((d:A)*γ ≤ (j:A)*R)) d

theorem count_spec (pos : 0 < γ) (hγ : γ ≤ R) (hd : 0 < d) :
    let l := count γ R d
    0 < l ∧ l ≤ d ∧ (d:A)*γ ≤ (l:A)*R ∧ ∀ n : Nat, (d:A)*γ ≤ (n:A)*R → l ≤ n := by
  obtain ⟨m,lo,hi,h,s⟩ := WeightedScan.threshold_exists pos hγ hd
  have eq : count γ R d = m :=
    least_eq _ (decide_eq_true h) (fun n e => s n (of_decide_eq_true e)) hi
  rw [eq]
  exact ⟨lo,hi,h,s⟩

def weighted (K : Type u) [CommRing K] (pos : 0 < γ) (hγ : γ ≤ R) (hd : 0 < d) :
    WeightedScan.Code K γ R d := by
  have h := count_spec pos hγ hd
  have size := WeightedScan.packet_size pos hγ h.1 h.2.1 h.2.2.1
  let f := format h.1 h.2.1 size.2.1
  exact ⟨f.w,cutoff (2304*d) (count γ R d),f.c.sampled f.sample f.length,
    decoder _ f.length hd size.1 f.c,f.pos,f.fit,f.small,size.1,size.2.2,
    Nat.le_trans (f.c.sampled_cost _ _) (Nat.mul_le_mul_left _ f.small),
    fun good e => threshold _ _ hd _ f.c f.hits good (h.2.2.2 _ e)⟩

end Weighted

section Marginals
open Panel WeightedRows
variable {D : Type} [DecidableEq D] (alpha : Schedule D) (nd : alpha.entries.Nodup)

def scanner (K : Type u) [CommRing K] (B : Nat) (hd : 0 < d) : Scanner alpha d B K :=
  sharedScanner alpha nd B (marked K (by decide) (by decide) hd)

theorem scanner_valid (large : 16^8 ≤ alpha.size) (hd : 0 < d) (many : d ≤ B) :
    (scanner alpha nd K B hd).Valid 1000000000 := by
  obtain ⟨hm,hr⟩ := option_letters alpha
  have gap : 16^8 * (options alpha).entries.countP Option.isNone ^ 1 ≤ alpha.size ^ 1 := by
    simpa [hr] using large
  let C := marked K (a:=1) (b:=8) (by decide) (by decide) hd
  obtain ⟨_,fc,bc,f,b⟩ := MarkedRows.shared (digitNetwork alpha nd K) Option.isNone C
    (L:=2) (by decide) (by decide) many hm gap (by decide) (Nat.le_of_eq (digit_cost alpha nd))
  refine ⟨?_,?_,?_,?_⟩
  · rw [Nat.mul_one] at fc
    exact Nat.le_trans fc (by
      change _ * 8 * B * alpha.size^d * 2 ≤ _
      grind)
  · rw [Nat.mul_one] at bc
    exact Nat.le_trans bc (by
      change _ * 8 * B * alpha.size^d * 2 ≤ _
      grind)
  · intro X i k hk
    exact (f (fun j => unlist (X j)) i (List.ofFn k) (by simp) ((Panel.marked alpha k).mp hk)).trans
      (digit_forward alpha nd (X i) k)
  · intro Y i x
    have hx : List.ofFn x ∈ words alpha.entries d :=
      (mem_words _ _ _).mpr ⟨by simp, fun j _ => alpha.covers j⟩
    exact (b (fun j => unlist (Y j)) i (List.ofFn x) hx).trans
      (digit_reverse alpha nd (Y i) x)

end Marginals
end ThinMatmul.Sampler.Greedy
