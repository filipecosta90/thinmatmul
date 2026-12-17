import ThinMatmul.BatchCanonicalRestriction
import ThinMatmul.MultiTransport
import ThinMatmul.MultiMirror
import ThinMatmul.MultiInitial

/-! A history contains only the combinatorial choices and interpolation
points of the batches. A derivation supplies all three concrete maps.
The role of the held leg can change between any two batches. -/
namespace ThinMatmul.MultiState
open Lean.Grind ThinMatmul.MultiTensor ThinMatmul.BatchCanonical ThinMatmul.Interpolate
universe u
variable {K : Type u} [Field K] {s l t : Nat} {A B C : Config s}

def parent (l a b r : Nat) : Block l :=
  ⟨fun _ => a+1,fun _ => b+r,fun _ => b+r+a,fun _ => false⟩

def child (a b c : Nat) (w : Labels l) : Block l :=
  ⟨fun _ => a+1,sourceLength a b c ∘ w,targetLength a b c ∘ w,fun i => decide (w i = 3)⟩

inductive History (K : Type u) : Config s → Config s → Type u where
  | stay (A : Config s) : History K A A
  | batch {l t I U V W p a b c d m n r : Nat} (π : Split s l t) (rest : Fin t → Shape)
      (hp : 0 < p) (size : (p+1)*r = b+c+a)
      (q : Fin (m+n-1) → K) (distinct : Function.Injective q)
      (w : Labels l) (selected : Selection w d m) :
    History K (π.config I U V W (parent l a b r) rest)
      (π.config (nextCopies I d m n) U (nextDot V p d n w) W (child a b c w) rest)
  | thenDo {A B C : Config s} : History K A B → History K B C → History K A C
  | turn {A B : Config s} : History K A B → History K A.turn B.turn
  | reflect {A B : Config s} : History K A B → History K A.reflect B.reflect

namespace History
noncomputable section
open scoped Classical

def run {A B : Config s} : History K A B → Restriction (A.tensor K) (B.tensor K)
  | .stay A => Restriction.pass A.distinct
  | .batch π rest hp size q distinct w S =>
      π.onBlock _ rest (a' := child _ _ _ w) (selected _ _ hp size q distinct w S)
  | .thenDo f g => f.run.thenDo g.run
  | .turn f => by
      rw [Config.tensor_turn, Config.tensor_turn]
      exact f.run.cycle
  | .reflect f => (Config.swapIn _).thenDo (f.run.mirror.thenDo (Config.swapOut _))

def perform {l t I U V W p a b c d m n r : Nat} (π : Split s l t) (rest : Fin t → Shape)
    (hp : 0 < p) (size : (p+1)*r = b+c+a)
    (q : Fin (m+n-1) → K) (distinct : Function.Injective q)
    (w : Labels l) (room : m^d ≤ (typeWords w).length) :
    History K (π.config I U V W (parent l a b r) rest)
      (π.config (nextCopies I d m n) U (nextDot V p d n w) W (child a b c w) rest) :=
  .batch π rest hp size q distinct w (Classical.choice (Interpolate.select w room))

def cost (A : Config s) (L : Fin s → Nat) :=
  A.copies * A.xy * A.yz * A.zx * (List.ofFn L).prod

variable (f : History K A B) (L : Fin s → Nat)
    (large : ∀ i, (A.factors i).need ≤ L i)
    (q : ∀ i, Fin (L i) → K) (distinct : ∀ i, Function.Injective (q i))

def formula : Rank (B.tensor K) :=
  (show Rank (A.tensor K) from
    ⟨A.Wire,inferInstance,A.wires L,A.wires_nd L,⟨A.weights q,A.weights_valid q large distinct⟩⟩).restrict f.run

theorem terms : (f.formula L large q distinct).terms = cost A L := A.wires_size L

end
end History
end ThinMatmul.MultiState
