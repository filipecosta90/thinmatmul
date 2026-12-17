import ThinMatmul.PacketTranspose

/-!
Section 3. A single finite formula suffices for all its tensor powers.
The generic contraction covers matrix multiplication with outer sizes
b,k and contraction index Fin b. Words vary on all input coordinates,
so the theorem is for arbitrary arrays, including non-decomposable ones.
-/
namespace ThinMatmul.PowerFormula
open Lean.Grind ThinMatmul.ScanCircuit ThinMatmul.WeightedRows
open ThinMatmul.Transpose (Network)
open ThinMatmul.PacketRecovery (packet_swap)
universe u
variable {I J R T O D : Type} {K : Type u}

/-- N realizes the first forms A. The same row may be selected many times.
B prepares the right vectors and C decodes the products. -/
structure Seed (K : Type u) (I J R T O : Type) where
  N : Network K I R
  A : R → I → K
  mark : R → Bool
  entry : R → I
  wires : List T
  choose : T → R
  inputs : List J
  B : T → J → K
  outputs : List O
  C : O → T → K

/-- A contraction described by a list of pairs for each output. -/
structure Target (I J O D : Type) where
  indices : List D
  left : O → D → I
  right : O → D → J

def matrixTarget (b k : Nat) :
    Target (Fin b × Fin b) (Fin b × Fin k) (Fin b × Fin k) (Fin b) :=
  ⟨List.finRange b, fun o j => (o.1,j), fun o j => (j,o.2)⟩

variable (S : Seed K I J R T O) (M : Target I J O D)

def Target.contract [CommRing K] (X : List I → K) (Y : List J → K) (o : List O) :=
  sumOn (words M.indices o.length)
    (fun z => X (o.zipWith M.left z) * Y (o.zipWith M.right z))

def Seed.Valid [CommRing K] :=
  ∀ (x : I → K) (y : J → K) (o : O),
    ScanCircuit.dot S.wires S.C o (fun t =>
      ScanCircuit.dot S.N.inputs.entries S.A (S.choose t) x * ScanCircuit.dot S.inputs S.B t y) =
    sumOn M.indices (fun j => x (M.left o j) * y (M.right o j))

def Seed.power [CommRing K] (X : List I → K) (Y : List J → K) (o : List O) :=
  tensor S.wires S.C o (fun ts =>
    tensor S.N.inputs.entries S.A (ts.map S.choose) X * tensor S.inputs S.B ts Y)

variable [CommRing K]

theorem sum_append (l r : List T) (f : T → K) :
    sumOn (l ++ r) f = sumOn l f + sumOn r f := by
  induction l <;> simp_all only [List.nil_append, List.cons_append, sumOn_cons, sumOn_nil] <;> grind

theorem sum_map (l : List T) (g : T → I) (f : I → K) :
    sumOn (l.map g) f = sumOn l (fun a => f (g a)) := by
  simp only [sumOn, List.map_map, Function.comp_def]

theorem sum_flat (l : List T) (g : T → List I) (f : I → K) :
    sumOn (l.flatMap g) f = sumOn l (fun a => sumOn (g a) f) := by
  induction l <;> simp_all only [List.flatMap_nil, List.flatMap_cons, sum_append,
    sumOn_nil, sumOn_cons]

theorem Seed.power_correct (valid : S.Valid M) (X : List I → K) (Y : List J → K)
    (o : List O) : S.power X Y o = M.contract X Y o := by
  unfold Seed.power Target.contract
  induction o generalizing X Y with
  | nil => simp [tensor, words]; grind
  | cons i o ih =>
    rw [tensor, ← tensor_dot]
    simp only [List.map_cons, tensor]
    rw [show (fun ts : List T => ScanCircuit.dot S.wires S.C i (fun t =>
          ScanCircuit.dot S.N.inputs.entries S.A (S.choose t) (fun c =>
            tensor S.N.inputs.entries S.A (ts.map S.choose) (fun v => X (c::v))) *
          ScanCircuit.dot S.inputs S.B t (fun c => tensor S.inputs S.B ts (fun v => Y (c::v))))) =
        (fun ts => sumOn M.indices (fun j =>
          tensor S.N.inputs.entries S.A (ts.map S.choose) (fun v => X (M.left i j::v)) *
          tensor S.inputs S.B ts (fun v => Y (M.right i j::v)))) from
        funext fun ts => valid _ _ i]
    rw [tensor_sum, List.length_cons, words, sum_flat]
    simp only [ih, sum_map, List.zipWith_cons_cons]

theorem tensor_sum_swap (o : List O) (z : List D) (f : List T → D → K) :
    tensor S.wires S.C o (fun t => sumOn z (f t)) =
      sumOn z (fun i => tensor S.wires S.C o (fun t => f t i)) := by
  exact tensor_sum _ _ _ _ (fun i t => f t i)

/-- Block substitution. z is the list of inner block coordinates,
and X,Y are one fixed output row and column of each input block. -/
theorem Seed.block_correct (valid : S.Valid M) {U : Type} (z : List U) (X : U → List I → K)
    (Y : U → List J → K) (o : List O) :
    tensor S.wires S.C o (fun ts => sumOn z (fun i =>
      tensor S.N.inputs.entries S.A (ts.map S.choose) (X i) *
      tensor S.inputs S.B ts (Y i))) =
    sumOn z (fun i => M.contract (X i) (Y i) o) := by
  rw [tensor_sum_swap S]
  exact congrArg (sumOn z) (funext fun i => S.power_correct M valid (X i) (Y i) o)

end ThinMatmul.PowerFormula
