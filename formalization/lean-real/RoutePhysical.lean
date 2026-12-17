import RoutePath
import ThinMatmul.SpareCopies
namespace ThinMatmul.PackedBranch.Parallel
open Lean.Grind ThinMatmul.MultiTensor ThinMatmul.MultiState
open PackedHistory (Batch Rank Active)
open PackedRestriction (Siblings Node)
open ScanCircuit (sumOn)
universe u
variable {K : Type u} [CommRing K] {X Y Z R : Type} {s t l I Q U V W v a b c r n : Nat}
  {T D A B : Tensor K} {w : Batch} {e : Bool}
noncomputable section
open scoped Classical
open SpareCopies (Linear Vec Op scale plus)

namespace Physical
variable {P : Type} {xs : List X} {ys : List Y} {zs : List Z}
  {p : X → Option P} {q : Y → Option P} {r : Z → Option P}
  {m : Y → X → K} {g : Z → Y → K} {A B : Op K P}

/-- A missing address is a zero column. No injectivity is needed
to transport a linear combination through a layer. -/
def basis (i : Option P) : Vec K P := fun x => if i = some x then 1 else 0

def spread (xs : List X) (p : X → Option P) (c : X → K) : Vec K P :=
  fun j => sumOn xs fun x => c x * basis (p x) j

def Isolated (xs : List X) (p : X → Option P) (x : X) (z : P) :=
  x ∈ xs ∧ p x = some z ∧ ∀ y ∈ xs, p y = some z → y = x

def Separate (xs : List X) (p : X → Option P) :=
  ∀ x ∈ xs, ∀ z, p x = some z → Isolated xs p x z

theorem seen {x : X} {z : P} (nd : xs.Nodup) (hit : Isolated xs p x z)
    (v : X → K) : spread xs p v z = v x := by
  refine Eq.trans ?_ (pick xs nd x hit.1 v)
  apply congr_sum
  intro t ht
  have e : p t = some z ↔ x = t :=
    ⟨fun h => (hit.2.2 _ ht h).symm,fun eq => eq ▸ hit.2.1⟩
  simp only [basis,delta,e]
  exact CommSemiring.mul_comm ..

theorem unseen {z : P} (miss : ∀ x ∈ xs, p x ≠ some z) (v : X → K) :
    spread xs p v z = 0 := by
  apply PackedRestriction.vanish
  intro x hx
  simp [basis,miss x hx,Semiring.mul_zero]

theorem spike [DecidableEq X] (nd : xs.Nodup) {x : X} (hx : x ∈ xs) :
    spread xs p (delta (K:=K) x) = basis (p x) := by
  funext t
  exact pick xs nd x hx (fun i => basis (p i) t)

structure Step (xs : List X) (ys : List Y) (p : X → Option P) (q : Y → Option P)
    (m : Y → X → K) (A : Op K P) : Prop where
  linear : SpareCopies.Linear A
  column : ∀ y ∈ ys, A (basis (q y)) = spread xs p (m y)

theorem at_points (h : SpareCopies.Linear A) (nd : xs.Nodup) (inj : Separate xs p)
    (active : ∀ y ∈ ys, ∀ x ∈ xs, ∀ z, p x = some z → A (basis (q y)) z = m y x)
    (off : ∀ y ∈ ys, ∀ z, (∀ x ∈ xs, p x ≠ some z) → A (basis (q y)) z = 0) :
    Step xs ys p q m A := by
  refine ⟨h,?_⟩
  intro y hy
  funext z
  by_cases hit : ∃ x ∈ xs, p x = some z
  · obtain ⟨x,hx,e⟩ := hit
    exact (active y hy x hx z e).trans (seen nd (inj x hx z e) (m y)).symm
  · have miss : ∀ x ∈ xs, p x ≠ some z := fun x hx e => hit ⟨x,hx,e⟩
    exact (off y hy z miss).trans (unseen miss (m y)).symm

theorem linear_sum {f : X → Vec K P} (l : List X) (h : SpareCopies.Linear A) :
    A (fun z => sumOn l (fun i => f i z)) = fun z => sumOn l (fun i => A (f i) z) := by
  induction l with
  | nil => exact h.zero
  | cons i l ih =>
    change A (plus (f i) _) = plus (A (f i)) _
    rw [h.add]
    exact congrArg (plus (A (f i))) ih

theorem Step.total (e : Step xs ys p q m A) (v : Y → K) :
    A (spread ys q v) = spread xs p (fun x => sumOn ys fun y => v y * m y x) := by
  refine (linear_sum (f:=fun y => scale (v y) (basis (q y))) ys e.linear).trans ?_
  funext z
  change sumOn ys (fun y => A (scale (v y) _) z) = _
  refine Eq.trans ?_ (PacketRecovery.packet_swap
    (fun x y => v y * m y x * basis (p x) z) xs ys |>.symm.trans ?_)
  · apply congr_sum
    intro y hy
    rw [e.linear.mul,e.column y hy]
    simp only [scale,spread,mul_sum,Semiring.mul_assoc]
  · exact congr_sum xs fun x _ => (sum_mul ys (fun y => v y * m y x) (basis (p x) z)).symm

theorem Step.join (e : Step xs ys p q m A) (f : Step ys zs q r g B) :
    Step xs zs p r (fun z x => sumOn ys fun y => g z y * m y x) (A ∘ B) := by
  refine ⟨e.linear.comp f.linear,?_⟩
  intro z hz
  rw [Function.comp_apply,f.column z hz,e.total]

end Physical
end
end ThinMatmul.PackedBranch.Parallel
