import ThinMatmul.IntegralList
import ThinMatmul.Narrow
import ThinMatmul.PanelSchedule

/-!
# Grouping a rectangular formula by its first forms

Use one network for the first forms on all u*v positions, one
right network per column of a block, and one output network per
row. The same panel table serves all output coordinates.
-/
namespace ThinMatmul.GroupedRect
open Lean.Grind ScanCircuit PowerFormula PacketRecovery Transpose
open FiniteFormula (Grid grid)
open Copies (combine major minor join_split sum_blocks)
universe w
variable {K : Type w} [CommRing K] {a b k u v m : Nat} {A Q : Type}

structure Recipe (K : Type w) (a b k : Nat) (A Q : Type) where
  pool : Schedule A
  distinct : pool.entries.Nodup
  wires : Schedule Q
  key : Q → A
  first : A → Grid a b → K
  right : Q → Grid b k → K
  decode : Grid a k → Q → K

namespace Recipe
variable (F : Recipe K a b k A Q)

def Correct :=
  ∀ (x : Grid a b → K) (y : Grid b k → K) (o : Grid a k),
    sumOn F.wires.entries (fun q => F.decode o q *
      (ScanCircuit.dot (grid a b).entries F.first (F.key q) x * ScanCircuit.dot (grid b k).entries F.right q y)) =
    sumOn (List.finRange b) (fun j => x (o.1,j)*y (j,o.2))

structure Networks (u v : Nat) where
  first : Network K (Grid u v × Grid a b) (Grid u v × A)
  right : Network K (Grid b k) Q
  decode : Network K Q (Grid a k)
  first_ok : ∀ x i z, first.eval x (i,z) =
    ScanCircuit.dot (grid a b).entries F.first z (fun t => x (i,t))
  right_ok : ∀ y q, right.eval y q = ScanCircuit.dot (grid b k).entries F.right q y
  decode_ok : ∀ y o, decode.eval y o = ScanCircuit.dot F.wires.entries F.decode o y

variable [DecidableEq A]

def panels (m : Nat) :=
  Group.panels F.key F.wires.entries F.pool.entries m

omit [CommRing K] in
theorem panel_count (m : Nat) :
    (F.panels m).length * m ≤ F.pool.size*m + F.wires.size :=
  Group.grouping _ _ _ F.distinct _

variable [DecidableEq Q] (C : F.Networks u v) {P : Panel.Plan u v m}
    (D : Panel.Fast K P) (hv : 0 < m)

def dispatch (X : A → Fin u → Fin v → K) (Y : Q → Fin v → K) :=
  let table := tabulate (F.panels m) (fun _ _ => 0) (fun p =>
    let out := D.eval (X p.1) (Group.pack F.key F.wires.entries Y p)
    tabFin (fun _ => 0) (fun i => tabFin 0 (out i)))
  fun q i => table (Group.address F.key F.wires.entries m q) i
    (Group.slot F.key F.wires.entries hv q)

theorem dispatch_eq (valid : D.Valid) (X : A → Fin u → Fin v → K) (Y : Q → Fin v → K)
    (q : Q) (i : Fin u) :
    F.dispatch D hv X Y q i = sumOn (List.finRange v) (fun j => X (F.key q) i j * Y q j) := by
  unfold dispatch panels
  simp only [tabFin_eq]
  rw [tabulate_mem _ _ _ _ (Group.address_mem F.key F.wires.entries hv F.pool.entries q
    (F.wires.covers _) (F.pool.covers _)),D.eval_eq valid,P.correct K]
  apply congrArg (sumOn _)
  funext j
  rw [Group.read_pack F.key F.wires.entries hv q (F.wires.covers _) Y j]
  rfl

variable (X : Grid (a*u) (b*v) → K) (Y : Grid (b*v) k → K)

def unpack (X : Grid (a*u) (b*v) → K) (j : Grid u v × Grid a b) :=
  X (combine j.2.1 j.1.1,combine j.2.2 j.1.2)

def prepare (Y : Grid (b*v) k → K) (j : Fin v) (t : Grid b k) :=
  Y (combine t.1 j,t.2)

def productTable :=
  let first := C.first.eval (unpack X)
  let right := tabFin (fun _ => 0) (fun j => C.right.eval (prepare Y j))
  F.dispatch D hv (fun z i j => first ((i,j),z)) (fun q j => right j q)

def blocks :=
  let products := F.productTable C D hv X Y
  tabFin (fun _ => 0) (fun i => C.decode.eval (fun q => products q i))

theorem blocks_correct (valid : D.Valid) (ok : F.Correct) (i : Fin u) (o : Grid a k) :
    F.blocks C D hv X Y i o =
      sumOn (List.finRange (b*v)) (fun j => X (combine o.1 i,j)*Y (j,o.2)) := by
  unfold blocks productTable
  simp only [tabFin_eq,C.decode_ok,F.dispatch_eq D hv valid,C.first_ok,C.right_ok]
  change sumOn F.wires.entries (fun q => F.decode o q *
    sumOn (List.finRange v) (fun j =>
      ScanCircuit.dot (grid a b).entries F.first (F.key q) (fun t => unpack X ((i,j),t)) *
      ScanCircuit.dot (grid b k).entries F.right q (prepare Y j))) = _
  simp only [← sumOn_mul]
  rw [packet_swap]
  unfold Correct at ok
  simp only [ok,prepare,unpack]
  rw [packet_swap]
  exact sum_blocks (fun j => X (combine o.1 i,j)*Y (j,o.2))

def execute (hu : 0 < u) (o : Grid (a*u) k) :=
  F.blocks C D hv X Y (minor hu o.1) (major hu o.1,o.2)

theorem execute_correct (valid : D.Valid) (ok : F.Correct) (hu : 0 < u) (o : Grid (a*u) k) :
    F.execute C D hv X Y hu o =
      sumOn (List.finRange (b*v)) (fun j => X (o.1,j)*Y (j,o.2)) := by
  rw [execute,F.blocks_correct C D hv X Y valid ok]
  simp only [join_split]

end Recipe
end ThinMatmul.GroupedRect
