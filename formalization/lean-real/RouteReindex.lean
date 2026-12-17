import RouteTrim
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
variable {P T : Type} {xs : List X} {ys : List Y} {zs : List Z}
  {p : X → Option P} {q : Y → Option P}
  {m : Y → X → K} {A : Op K P} {B : Op K T}

theorem step_id [DecidableEq X] (nd : xs.Nodup)
    (j : Y → X) (mem : ∀ y ∈ ys, j y ∈ xs)
    (coord : ∀ y ∈ ys, q y = p (j y))
    (same : ∀ y ∈ ys, ∀ x ∈ xs, m y x = delta (j y) x) : Step xs ys p q m id := by
  refine ⟨⟨fun _ _ => rfl,fun _ _ => rfl⟩,?_⟩
  intro y hy
  rw [id_eq,coord y hy,← spike nd (mem y hy)]
  exact funext fun z => congr_sum _ fun x hx => congrArg (· * _) (same y hy x hx).symm

theorem linear_across {A : Vec K P → Vec K T} (h : SpareCopies.Linear A)
    (xs : List X) (f : X → Vec K P) :
    A (fun z => sumOn xs (fun i => f i z)) = fun z => sumOn xs (fun i => A (f i) z) := by
  induction xs with
  | nil => exact h.zero
  | cons i l ih =>
    change A (plus (f i) _) = plus (A (f i)) _
    rw [h.add]
    exact congrArg (plus (A (f i))) ih

/-- Change the physical space arbitrarily at both ends. Only the
incoming scheduled columns and the images of outgoing row addresses
need to be respected by the new realization. -/
theorem Step.carry (e : Step xs ys p q m A) {p' : X → Option T} {q' : Y → Option T}
    (inject : Vec K P → Vec K T) (lin : SpareCopies.Linear inject)
    (src : ∀ x ∈ xs, inject (basis (p x)) = basis (p' x))
    (linB : SpareCopies.Linear B)
    (dst : ∀ y ∈ ys, B (basis (q' y)) = inject (A (basis (q y)))) :
    Step xs ys p' q' m B := by
  refine ⟨linB,?_⟩
  intro y hy
  rw [dst y hy,e.column y hy]
  refine (linear_across lin xs (fun x => scale (m y x) (basis (p x)))).trans ?_
  funext z
  apply congr_sum
  intro i hi
  rw [lin.mul,src i hi]
  rfl

/-- A basis-preserving injection into a subarray, zero elsewhere. -/
def push (j : P → T) (x : Vec K P) : Vec K T := fun t =>
  if h : ∃ i, j i = t then x h.choose else 0

theorem push_lin (j : P → T) : SpareCopies.Linear (push (K:=K) j) := by
  constructor
  · intro x y
    funext t
    simp only [push,plus]
    split <;> simp [AddCommMonoid.add_zero]
  · intro a x
    funext t
    simp only [push,scale]
    split <;> simp [Semiring.mul_zero]

theorem push_basis {j : P → T} (inj : Function.Injective j) (x : Option P) :
    push j (basis (K:=K) x) = basis (x.map j) := by
  funext z
  cases x with
  | none => simp [push,basis]
  | some x =>
    by_cases h : ∃ i, j i = z
    · have eq : x = h.choose ↔ j x = z :=
        ⟨fun e => e.symm ▸ h.choose_spec,fun e => inj (e.trans h.choose_spec.symm)⟩
      simp [push,basis,h,eq]
    · have ne : j x ≠ z := fun e => h ⟨x,e⟩
      simp [push,basis,h,ne]

theorem Step.extend (e : Step xs ys p q m A) (src dst : P → T)
    (is : Function.Injective src) (lin : SpareCopies.Linear B)
    (exec : ∀ y ∈ ys, B (basis ((q y).map dst)) = push src (A (basis (q y)))) :
    Step xs ys (fun x => (p x).map src) (fun y => (q y).map dst) m B :=
  e.carry (push src) (push_lin _) (fun _ _ => push_basis is _) lin exec

end Physical
end
end ThinMatmul.PackedBranch.Parallel
