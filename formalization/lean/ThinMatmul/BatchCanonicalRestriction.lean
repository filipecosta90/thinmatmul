import ThinMatmul.BatchRestriction
import ThinMatmul.BatchCanonicalSource
import ThinMatmul.BatchCanonicalTarget

/-!
# Companion Lemma D.1 as a restriction between canonical states

The input consists of I independent copies of s ordinary convolutions
with one dot of size V shared by the readers. Applying three concrete
linear maps gives the child state with its own copy and dot counts.
The maps are closed under further composition by Maps.Valid.comp.
-/

namespace ThinMatmul.BatchCanonical
open Lean.Grind ThinMatmul.MultiTensor ThinMatmul.Interpolate
universe u
variable {K : Type u} [Field K] {s p a b c d m n r k : Nat}

noncomputable def selected (I V : Nat) (hp : 0 < p) (size : (p+1)*r = b+c+a)
    (q : Fin (m+n-1) → K) (distinct : Function.Injective q)
    (w : Labels s) (S : Selection w d m) :
    Restriction (roots K I V s a b r) (children K I V p a b c d m n w) :=
  ((source K I V s p a b r d m n).thenDo
    ⟨_,BatchRestriction.valid S I V hp size q distinct⟩).thenDo (target K a b c I V d m n hp w)

theorem restrict (I V : Nat) (hp : 0 < p) (size : (p+1)*r = b+c+a)
    (q : Fin (m+n-1) → K) (distinct : Function.Injective q)
    (w : Labels s) (room : m^d ≤ (typeWords w).length) :
    ∃ f : Maps (roots K I V s a b r) (children K I V p a b c d m n w), f.Valid := by
  obtain ⟨S⟩ := Interpolate.select w room
  exact ⟨_,(selected I V hp size q distinct w S).valid⟩

theorem batch (I V : Nat) (hp : 0 < p) (size : (p+1)*r = b+c+a)
    (pos : 0 < k) (short : s ≤ k^8) (small : n ≤ 2^(21*k))
    (q : Fin (2^k+n-1) → K) (distinct : Function.Injective q) (w : Labels s) :
    let d := digits w k
    1 ≤ T d (2^k) n ∧ T d (2^k) n ≤ 2^(165*k) ∧
      ∃ f : Maps (roots K I V s a b r) (children K I V p a b c d (2^k) n w), f.Valid :=
  ⟨(T_bounds ..).1,copy_growth pos short small w,restrict I V hp size q distinct w (digit_room w k)⟩

end ThinMatmul.BatchCanonical
