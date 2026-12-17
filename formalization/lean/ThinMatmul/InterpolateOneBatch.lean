import ThinMatmul.InterpolateGroups

/-!
# Companion Lemma D.1, with all incomplete groups discarded

Parameters a+1 and p+1 are the held length and the input dot size.
The words use d base-m digits, with n the length of each new dot.
All coefficient identities are over a field admitting m+n-1 distinct
evaluation points. The copy and dot schedules count their remaining
coordinates explicitly, including the d=0 case.
-/

namespace ThinMatmul.Interpolate
open Lean.Grind ThinMatmul.Panel ThinMatmul.PackedDigit
universe u
variable {K : Type u} [Field K] {a b c r d s m n p I V : Nat} {w : Labels s}

theorem per_group {L M : Nat} (x y z g : Fin L) (i j t : Fin M)
    {A : Type} (l : List A) (X Y Z : A → K) (W : K) :
    total l (fun a =>
      (if x=g then X a else 0) * (if y=g ∧ i=t then Y a else 0) *
      (if z=g ∧ j=t then Z a else 0) * W) =
    if x=g ∧ y=g ∧ z=g ∧ i=t ∧ j=t then total l (fun a => X a * Y a * Z a * W) else 0 := by
  by_cases hx : x=g
  · by_cases hy : y=g ∧ i=t
    · by_cases hz : z=g ∧ j=t
      · simp [hx,hy.1,hy.2,hz.1,hz.2]
      · simp [hx,hy.1,hy.2,hz,Semiring.mul_zero,Semiring.zero_mul,total_zero]
    · have h : ¬(y=g ∧ z=g ∧ i=t ∧ j=t) := fun e => hy ⟨e.1,e.2.2.1⟩
      simp [hx,hy,h,Semiring.mul_zero,Semiring.zero_mul,total_zero]
  · simp [hx,Semiring.zero_mul,total_zero]

def Selection.run (S : Selection w d m) (b c r : Nat) (q : Fin (m+n-1) → K)
    (t : Fin s → Fin (a+1)) (X Y : Fin s → Nat)
    (x h k : OutputCopy I d m n) (y u : OutputDot V p s d n) : K :=
  let W : K := S.parent b c r t (attach y.2.2 X) (attach u.2.2 Y) x.2 h.2 k.2
  total (List.finRange (copyCount I d m n)) fun g =>
    total (List.finRange (dotCount V p s)) fun z =>
      total (evaluations d m n) fun e =>
        (if x.1 = g then held q e x.2 else 0) *
        (if h.1 = g ∧ y.1 = z then first q e h.2 y.2.1 else 0) *
        (if k.1 = g ∧ u.1 = z then second q e k.2 u.2.1 else 0) * W

theorem Selection.run_correct (S : Selection w d m) (hp : 0 < p)
    (size : (p+1)*r = b+c+a) (q : Fin (m+n-1) → K) (distinct : Function.Injective q)
    (t : Fin s → Fin (a+1)) (X Y : Fin s → Nat)
    (hx : ∀ i, X i < sourceLength a b c (w i))
    (hy : ∀ i, Y i < targetLength a b c (w i))
    (x h k : OutputCopy I d m n) (y u : OutputDot V p s d n)
    (ey : y ∈ returned V d n hp w) (eu : u ∈ returned V d n hp w) :
    S.run b c r q t X Y x h k y u =
      if x=h ∧ h=k ∧ y=u then convolutionBlocks w t X Y else 0 := by
  have fy : y.2.2 ∈ dots hp s w := (mem_cross.mp (mem_cross.mp ey).2).2
  have fu : u.2.2 ∈ dots hp s w := (mem_cross.mp (mem_cross.mp eu).2).2
  unfold Selection.run
  dsimp only
  simp only [per_group x.1 h.1 k.1 _ y.1 u.1 _ _ (fun e => held q e x.2)
    (fun e => first q e h.2 y.2.1) (fun e => second q e k.2 u.2.1)]
  rw [whole_groups,S.restricted size q distinct t _ _
    (attach_shape hp w _ _ fy _ hx) (attach_shape hp w _ _ fu _ hy),
    return_dot hp w _ _ fy fu]
  split <;> split <;> (try split) <;> (try split) <;> grind

theorem exact_batch (I V : Nat) (hp : 0 < p)
    (size : (p+1)*r = b+c+a) (q : Fin (m+n-1) → K) (distinct : Function.Injective q)
    (w : Labels s) (room : m^d ≤ (typeWords w).length) :
    ∃ S : Selection w d m,
      1 ≤ T d m n ∧ T d m n ≤ (8*d*(max m n)^2+1)^3 ∧
      copyCount I d m n * (evaluations d m n).length ≤ I ∧
      dotCount V p s * (p+1)^s ≤ V ∧
      (outputs I d m n).Nodup ∧
      (outputs I d m n).length = m^d * (I / (T d m n * (m+n-1)^d)) ∧
      (returned V d n hp w).Nodup ∧
      (returned V d n hp w).length = V / (p+1)^s * n^d * p^((List.ofFn w).count 0) ∧
      ∀ (t : Fin s → Fin (a+1)) (X Y : Fin s → Nat),
        (∀ i, X i < sourceLength a b c (w i)) →
        (∀ i, Y i < targetLength a b c (w i)) →
      ∀ (x h k : OutputCopy I d m n) (y u : OutputDot V p s d n),
        y ∈ returned V d n hp w → u ∈ returned V d n hp w →
        S.run b c r q t X Y x h k y u =
          if x=h ∧ h=k ∧ y=u then convolutionBlocks w t X Y else 0 := by
  obtain ⟨S⟩ := select w room
  obtain ⟨lo,hi⟩ := T_bounds d m n
  obtain ⟨e,f,g,h,j,k⟩ := group_sizes I V d m n hp w
  exact ⟨S,lo,hi,e,f,g,h,j,k,S.run_correct hp size q distinct⟩

end ThinMatmul.Interpolate
