import ThinMatmul.ReaderPolicyDyadicTime

/-!
# The guard for a reader inside a single physical window

Multiplying the larger of the two shared dimensions by the live
length gives a quantity that can only decrease. This remains true
when an exchange reverses the monomial or the two axes trade places.
-/
namespace ThinMatmul.ReaderPolicy
open Lean.Grind BlockVariance BlockVariance.Reader ReaderResidue
universe u
variable {K : Type u} [CommRing K] {N : Nat}
    {l : List (Reader K N)} {a : Reader K N}

def cap (p : Shape N) := max p.v p.w

def mass (p : Shape N) := cap p * p.L

theorem orient_le (p : Shape N) (other : Bool) :
    (p.orient other).v ≤ cap p ∧ (p.orient other).w ≤ cap p := by
  cases other
  · exact ⟨Nat.le_max_left _ _,Nat.le_max_right _ _⟩
  · exact ⟨Nat.le_max_right _ _,Nat.le_max_left _ _⟩

private theorem step_le {n : Nat} (hn : 0 < n) (s b : Bool) (v : Nat) :
    ReaderSwap.update s b true n v * childLength s b n ≤ v * (n+1) := by
  cases s <;> cases b
  · exact ReaderSwap.update_le hn false false true v
  · exact Nat.mul_le_mul_right _ (ReaderSwap.update_skip hn false true true v (by decide))
  · exact ReaderSwap.update_le hn true false true v
  · exact ReaderSwap.update_le hn true true true v

theorem child_mass {m : Nat} {D : Digits N m} {k : Fin m} (c : Safe D k) (b : Bool) :
    mass (c.child b) ≤ mass c.base := by
  let x := c.base.orient c.other
  let n := D.n k
  let r := childLength (D.second k) b n
  have hv : (c.child b).v * r ≤ cap c.base * (n+1) :=
    Nat.le_trans (step_le (D.pos k) (D.second k) b x.v)
      (Nat.mul_le_mul_right _ (orient_le _ _).1)
  have hw : (c.child b).w * r ≤ cap c.base * (n+1) :=
    Nat.mul_le_mul (orient_le c.base c.other).2 (child_le _ _ _)
  have h : cap (c.child b) * r ≤ cap c.base * (n+1) := by
    unfold cap
    rw [Nat.max_def]
    split
    · exact hw
    · exact hv
  change cap (c.child b) * (r * c.h) ≤ cap c.base * c.base.L
  rw [c.len, ← Nat.mul_assoc, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ h

theorem child_d {m : Nat} {D : Digits N m} {k : Fin m} (c : Safe D k) (b : Bool) :
    (c.child b).d = c.base.d := by
  change (c.base.orient c.other).d = c.base.d
  cases c.other <;> rfl

namespace Setup
variable (s : Setup l) (i : Cursor a l) (q : Word l)

theorem invariant (t : Nat) :
    mass (s.current i q t) ≤ mass (a.shape (i.label q)) ∧
      (s.current i q t).d = (a.shape (i.label q)).d := by
  induction t with
  | zero => exact ⟨Nat.le_refl _, rfl⟩
  | succ t ih =>
    by_cases ht : t < a.m
    · let k : Fin a.m := ⟨t, ht⟩
      change mass (s.current i q (k.val+1)) ≤ _ ∧ (s.current i q (k.val+1)).d = _
      rw [s.advance]
      cases e : s.pick i k q with
      | none => exact ih
      | some c =>
        have base := s.test_base i k q _ c e
        have h := child_mass c (i.label q k).fst
        have d := child_d c (i.label q k).fst
        rw [base] at h d
        exact ⟨Nat.le_trans h ih.1,d.trans ih.2⟩
    · rw [current,dite_eq_right ht]
      exact ih

theorem cap_of_length (t : Nat) (initial : cap (a.shape (i.label q)) ≤ N^92)
    (pos : 0 < (s.current i q t).L)
    (ratio : (a.shape (i.label q)).L ≤ (2*N)*(s.current i q t).L) :
    cap (s.current i q t) ≤ 2*N^93 := by
  apply Nat.le_of_mul_le_mul_right _ pos
  apply Nat.le_trans (s.invariant i q t).1
  apply Nat.le_trans (Nat.mul_le_mul initial ratio)
  rw [← Nat.mul_assoc,Nat.mul_comm (N^92),Nat.mul_assoc (2:Nat) N,← Nat.pow_succ']
  exact Nat.le_refl _

theorem room_of_length (k : Fin a.m) (f : Frame Nat) (hn : 4 ≤ N)
    (initial : cap (a.shape (i.label q)) ≤ N^92)
    (hh : 0 < s.shift f i.index)
    (hd : (a.shape (i.label q)).d ∣ s.shift f i.index)
    (len : (s.current i q k.val).L = (a.D.n k+1)*s.shift f i.index)
    (ratio : (a.shape (i.label q)).L ≤ (2*N)*(s.current i q k.val).L) :
    s.Room i k f (s.current i q k.val) := by
  have pos : 0 < (s.current i q k.val).L := by
    rw [len]; exact Nat.mul_pos (Nat.succ_pos _) hh
  exact ⟨hn,hh,by rw [(s.invariant i q k.val).2]; exact hd,len,
    Nat.le_trans (orient_le _ _).1 (s.cap_of_length i q k.val initial pos ratio)⟩

end Setup
end ThinMatmul.ReaderPolicy
