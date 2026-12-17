import RawPacket

/-! Handle partial final batches and test membership of a requested
row by scanning the finite row list. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
namespace ThinMatmul.RawPort
open Addressed Lean.Grind Std Transpose ScanCircuit WeightedScan GroupedRect
open BoundedBank (Allowed)
open PacketRecovery (Symbol symbols decode batchCost positions Position block batch_lt)
universe w v
variable {K : Type w} [Lean.Grind.CommRing K] {ok : K → Prop} {U I J : Type} (A : Safe ok U)
variable [DecidableEq I] [DecidableEq J] {F : Type v} [Lean.Grind.CommRing F] [LE F] [DecidableLE F]
  {γ R : F} {d B : Nat} (N : Network K J I) (s : I → F) {p M : ℕ}

variable (c : Code K γ R d) (safe : Allowed ok N.gates) (dec : Decoders ok c)

open ScanCost WeightedRows
attribute [local instance] Lean.Grind.Semiring.natCast
variable (X : (U → K) → Fin B → List J → K) (ins : ∀ i w, A.Has (fun x => X x i w))


def batchesFee (M : ℕ) := (M+8)+M*(packetFee M+1)+(M+8)

def batches (bank : State A p) (get : ∀ i w, Read (ins i w).val p)
    (g : RawCode N M) (sz : ∀ j < d, (WeightedScan.keys N s d j).length ≤ M)
    (lo : (positions N.inputs.entries d).entries.length ≤ M)
    (hi : (requested s N.outputs.entries γ d).length ≤ M)
    (spec : Spec c dec M) (room : B ≤ M) :
    let b := A.batches N s c safe dec X ins
    Built b p (batchesFee M) × (∀ i w, Read (b.result i w).val (p+batchesFee M)) := by
  let rows := requested s N.outputs.entries γ d
  let budget := batchCost c.E (positions N.inputs.entries d).size rows.length (costStart N s d)
  let Y (x : U → K) (k : Nat) (p : {w // w ∈ rows} × Fin c.w) :=
    oneBatch N s c (block (X x) k) p.1.val p.2
  let data (k : Nat) (V : Safe ok U) (av : A.Keeps V) (i : Fin c.w) (w : List J) :
      V.Has (fun x => block (X x) k i w) := by
    by_cases h : k*c.w + i.val < B
    · simp only [block,dite_eq_left h]
      exact av _ (ins _ _)
    · simp only [block,dite_eq_right h]
      exact V.nil
  let one (k : Nat) (_ : k ∈ List.range (cutoff B c.w)) (V : Safe ok U) (av : A.Keeps V) :
      V.Builds (2*budget) (fun D => ∀ p, D.Has (fun x => Y x k p)) := by
    let b := V.packet N s c safe dec (fun x => block (X x) k) (data k V av)
    exact ⟨b.dest,b.cost,b.saves,fun p => b.result _ p.1.property p.2⟩
  have step (k : Nat) (hk : k ∈ List.range (cutoff B c.w)) (V : Safe ok U)
      (av : A.Keeps V) (t : ℕ) (lift : Carry av t) (state : State V (p+(M+8)+t)) :
      Block V (fun x => Y x k) (one k hk V av) (p+(M+8)+t) (packetFee M) := by
    have load (i : Fin c.w) (w : List J) : Read (data k V av i w).val (p+(M+8)+t) := by
      by_cases h : k*c.w+i.val < B
      · simp only [data,h,↓reduceDIte]
        erw [mpr_val _ _ (by simp [block,h])]
        exact lift ((get _ _).spend (M+8))
      · simp only [data,h,↓reduceDIte]
        erw [mpr_val _ _ (by simp [block,h])]
        exact state.zero
    let r := packet V N s c safe dec (fun x => block (X x) k) (data k V av)
      state load g sz lo hi spec
    exact ⟨r.1,fun j => r.2 _ j.1.property _⟩
  let z := repeated A _ budget Y one (bank.widen (q:=p+(M+8)) (by omega)) step
  have small : (List.range (cutoff B c.w)).length ≤ M := by
    rw [List.length_range,cutoff_le_iff c.pos]
    exact room.trans (Nat.le_mul_of_pos_right M c.pos)
  let m := (List.range (cutoff B c.w)).length*(packetFee M+1)
  have cost : m ≤ M*(packetFee M+1) := Nat.mul_le_mul_right _ small
  have fee : p+(M+8)+m+(M+8) ≤ p+batchesFee M := by unfold batchesFee; omega
  unfold Safe.batches
  dsimp only
  refine ⟨⟨z.1.state.widen (show p+(M+8)+m ≤ p+batchesFee M by omega),
    Carry.widen z.1.keep (show m ≤ batchesFee M by omega),z.1.inputs⟩,?_⟩
  intro i w
  let j : Fin c.w := ⟨i.val % c.w,Nat.mod_lt _ c.pos⟩
  let k := i.val / c.w
  have hk : k ∈ List.range (cutoff B c.w) := List.mem_range.mpr (batch_lt c.pos i)
  let table (x : U → K) (w : List I) := (List.finRange c.w).map
    (fun t => (t,oneBatch N s c (block (X x) k) w t))
  have eq (x : U → K) : allBatches N s c (X x) i w =
      lookup j 0 (lookup w [] (rows.map fun u => (u,table x u))) := by
    unfold allBatches
    rw [lookup_map _ (fun l => batchTable N s c (block (X x) l)) _ hk]
    rfl
  by_cases hit : w ∈ rows
  · have keep (x : U → K) : lookup w [] (rows.map fun u => (u,table x u)) = table x w :=
      lookup_map _ (table x) _ hit
    have get (x : U → K) : lookup j 0 (table x w) = oneBatch N s c (block (X x) k) w j :=
      lookup_map _ (oneBatch N s c (block (X x) k) w) _ (List.mem_finRange _)
    unfold rows at hit
    simp only [hit,↓reduceDIte]
    erw [mpr_val _ _ (by exact funext eq)]
    erw [mpr_val _ _ (by exact funext fun x => (congrArg (lookup j 0) (keep x)).trans (get x))]
    exact ((z.2 k hk (⟨w,hit⟩,j)).spend (M+8)).widen fee
  · have no (x : U → K) := Bank.miss rows (table x) w hit []
    unfold rows at hit
    simp only [hit,↓reduceDIte]
    erw [mpr_val _ _ (by exact funext eq)]
    erw [mpr_val _ _ (by exact funext fun x => congrArg (lookup j 0) (no x))]
    exact (z.1.state.zero.spend (M+8)).widen fee

end ThinMatmul.RawPort
