import ThinMatmul.QuadraticCoordinates
import ThinMatmul.MultiOrient

/-! Interpolation over every field, without a classification of finite
fields. Either x ↦ x²−x omits a value c, giving a quadratic extension,
or one can choose a right inverse that never hits zero. The latter
builds arbitrarily many distinct field elements. -/
namespace ThinMatmul.Extension
open Lean.Grind ThinMatmul.Copies
universe u
variable {K : Type u} [Field K]

def Points (K : Type u) (m : Nat) := ∃ q : Fin m → K, Function.Injective q

theorem pair (K : Type u) [Field K] : Points K 2 := by
  refine ⟨fun i => if i = 0 then 0 else 1,?_⟩
  intro i j e
  have : (0:K) ≠ 1 := Field.zero_ne_one
  dsimp only at e
  split at e <;> split at e <;> first | contradiction | omega | grind

theorem arbitrary (h : ¬∃ c : K, Missing c) (m : Nat) : Points K m := by
  have onto (a : K) : ∃ x : K, x ≠ 0 ∧ x*x-x = a := by
    by_cases e : a = 0
    · exact ⟨1,Ne.symm Field.zero_ne_one,by grind⟩
    apply Classical.byContradiction
    intro no
    apply h
    refine ⟨a,fun x hx => no ⟨x,?_,hx⟩⟩
    intro ex
    apply e
    grind
  let f := fun a => Classical.choose (onto a)
  have pos : ∀ a, f a ≠ 0 := fun a => (Classical.choose_spec (onto a)).1
  have inv : ∀ a, f a*f a-f a = a := fun a => (Classical.choose_spec (onto a)).2
  induction m with
  | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨q,hq⟩ := ih
    refine ⟨Fin.cases 0 (f ∘ q),?_⟩
    intro i j e
    cases i using Fin.cases <;> cases j using Fin.cases
    · rfl
    · exact False.elim (pos _ e.symm)
    · exact False.elim (pos _ e)
    · rename_i i j
      change f (q i) = f (q j) at e
      exact congrArg Fin.succ (hq ((inv _).symm.trans ((by rw [e] :
        f (q i)*f (q i)-f (q i) = f (q j)*f (q j)-f (q j)).trans (inv _))))

omit [Field K] in
theorem square {m : Nat} (h : Points K m) (pos : 0 < m) (c : K) :
    Points (Quad c) (m*m) := by
  obtain ⟨q,hq⟩ := h
  refine ⟨fun j => ⟨q (major pos j),q (minor pos j)⟩,?_⟩
  intro i j e
  have u := hq (show q (major pos i) = q (major pos j) from congrArg Quad.a e)
  have v := hq (show q (minor pos i) = q (minor pos j) from congrArg Quad.b e)
  exact (join_split pos i).symm.trans ((by rw [u,v] : combine (major pos i) (minor pos i) = combine (major pos j) (minor pos j)).trans (join_split pos j))

structure Tower (K : Type u) [Field K] (h : Nat) where
  E : Type u
  [eval : Field E]
  a : Nat
  degree : a ≤ 2^h
  basis : Coordinates K E a
  points : Points E (2^(2^h))

attribute [instance] Tower.eval

theorem raise (K : Type u) [Field K] (h : Nat) : Nonempty (Tower K h) := by
  induction h with
  | zero => exact ⟨⟨K,1,by decide,trivial K,pair K⟩⟩
  | succ h ih =>
    obtain ⟨t⟩ := ih
    by_cases e : ∃ c : t.E, Missing c
    · obtain ⟨c,hc⟩ := e
      letI := Quad.field hc
      refine ⟨⟨Quad c,2*t.a,?_,Quad.double t.basis c,?_⟩⟩
      · rw [Nat.pow_succ,Nat.mul_comm]
        exact Nat.mul_le_mul_right _ t.degree
      · rw [Nat.pow_succ 2 h,Nat.mul_two,Nat.pow_add]
        exact square t.points (Nat.pow_pos (by decide)) c
    · exact ⟨⟨t.E,t.a,Nat.le_trans t.degree (Nat.pow_le_pow_right
        (by decide) (Nat.le_succ _)),t.basis,arbitrary e _⟩⟩

theorem sufficient (K : Type u) [Field K] (n k : Nat) :
    ∃ (E : Type u) (_ : Field E) (a : Nat), a ≤ 2*(n+k+1) ∧
      Nonempty (Coordinates K E a) ∧ MultiState.Available E n k := by
  let h := (n+k+1).log2+1
  obtain ⟨t⟩ := raise K h
  have lo : n+k+1 < 2^h := Nat.lt_log2_self
  have hi : 2^h ≤ 2*(n+k+1) := by
    unfold h
    rw [Nat.pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.log2_self_le (by omega))
  have room : 2^n + 2^(n+k) - 1 ≤ 2^(2^h) := by
    have u := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right n k)
    have v := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt lo)
    rw [Nat.pow_succ 2 (n+k)] at v
    omega
  obtain ⟨q,hq⟩ := t.points
  exact ⟨t.E,t.eval,t.a,Nat.le_trans t.degree hi,⟨t.basis⟩,q ∘ Fin.castLE room,
    fun _ _ e => Fin.ext (congrArg (@Fin.val (2^(2^h))) (hq e))⟩

end ThinMatmul.Extension
