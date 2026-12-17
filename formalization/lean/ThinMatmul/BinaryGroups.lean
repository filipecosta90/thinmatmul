import ThinMatmul.BinaryWords

/-!
# Returning p+2 ordinary dots from p+1 parent coordinates

Only whole parent groups are used. The new dot is the residual
group index, an n-ary word, and one p+2 coordinate for each
ordinary position of the prototype.
-/
namespace ThinMatmul.BinaryBatch
open Lean.Grind ThinMatmul.Panel ThinMatmul.Interpolate ThinMatmul.BatchRestriction
open ThinMatmul.PackedDigit ThinMatmul.DisjointRecovery
universe u
variable {K : Type u} [Field K] {a b c d m n p r s I V : Nat} {w : Labels s}

abbrev Dot (V p s d n : Nat) := Fin (dotCount V p s) × Digits d n × Digits s (p+2)

def layout (V p d n : Nat) (w : Labels s) :=
  PackedDigit.cross (List.finRange (dotCount V p s))
    (PackedDigit.cross (indices (Schedule.fin n) d) (dots (Nat.succ_pos (p+1)) s w))

def nextDot (V p d n : Nat) (w : Labels s) :=
  V / (p+1)^s * n^d * (p+2)^((List.ofFn w).count 0)

theorem layout_size (V p d n : Nat) (w : Labels s) :
    (layout V p d n w).length = nextDot V p d n w := by
  rw [layout,cross_length,cross_length,List.length_finRange,indices_size,
    Schedule.size_fin,dots_length,← Nat.mul_assoc]
  rfl

theorem layout_nd (V p d n : Nat) (w : Labels s) : (layout V p d n w).Nodup :=
  cross_nodup (List.nodup_finRange _)
    (cross_nodup (indices_nodup _ (List.nodup_finRange _) _) (dots_nodup ..))

variable (A : Laws K p a b c r) (S : Selection w d m)
    (q : Fin (m+n-1) → K)

def run (t : Digits s (a+1)) (X Y : Fin s → Nat)
    (x h k : OutputCopy I d m n) (y u : Dot V p s d n) :=
  let W := parent A S t (attach y.2.2 X) (attach u.2.2 Y) x.2 h.2 k.2
  total (List.finRange (copyCount I d m n)) fun g =>
    total (List.finRange (dotCount V p s)) fun z =>
      total (evaluations d m n) fun e =>
        (if x.1 = g then held q e x.2 else 0) *
        (if h.1 = g ∧ y.1 = z then first q e h.2 y.2.1 else 0) *
        (if k.1 = g ∧ u.1 = z then second q e k.2 u.2.1 else 0) * W

theorem run_correct (hw : Binary w) (distinct : Function.Injective q)
    (t : Digits s (a+1)) (X Y : Fin s → Nat)
    (hx : ∀ i, X i < sourceLength a b c (w i))
    (hy : ∀ i, Y i < targetLength a b c (w i))
    (x h k : OutputCopy I d m n) (y u : Dot V p s d n)
    (ey : y ∈ layout V p d n w) (eu : u ∈ layout V p d n w) :
    run A S q t X Y x h k y u =
      if x=h ∧ h=k ∧ y=u then convolutionBlocks w t X Y else 0 := by
  have pos : 0 < p+2 := Nat.succ_pos _
  have fy : y.2.2 ∈ dots pos s w := (mem_cross.mp (mem_cross.mp ey).2).2
  have fu : u.2.2 ∈ dots pos s w := (mem_cross.mp (mem_cross.mp eu).2).2
  unfold run
  dsimp only
  simp only [per_group x.1 h.1 k.1 _ y.1 u.1 _ _ (fun e => held q e x.2)
    (fun e => first q e h.2 y.2.1) (fun e => second q e k.2 u.2.1)]
  rw [whole_groups,restrict_words A S hw t _ _
    (attach_shape pos w _ _ fy _ hx) (attach_shape pos w _ _ fu _ hy) q distinct,
    return_dot pos w _ _ fy fu]
  split <;> split <;> (try split) <;> (try split) <;> grind

end ThinMatmul.BinaryBatch
