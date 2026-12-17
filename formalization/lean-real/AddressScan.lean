import AddressMany
import ThinMatmul.GroupedRectCutoff

/-! A bounded scalar network for each erasure mask suffices throughout
the scan. Encoding and padding only add or select wires. -/
namespace ThinMatmul.Addressed
open BoundedBank (Allowed)
open Lean.Grind Std Transpose ScanCircuit WeightedScan GroupedRect
open PacketRecovery (Symbol symbols decode batchCost positions Position block batch_lt)
universe w v

def Decoders {K : Type w} [CommRing K] {F : Type v} [CommRing F] [LE F]
    {γ R : F} {d : Nat} (ok : K → Prop) (c : Code K γ R d) :=
  ∀ good : Nat → Bool, {N : Network K (Symbol d c.D) (Fin c.w) //
    Allowed ok N.gates ∧ N.cost ≤ 2*(c.w*(symbols d c.D).size*2) ∧
    ∀ x, N.eval x = decode (c.C good) good x}

namespace Safe
open Bank (miss)
variable {K : Type w} [CommRing K] {ok : K → Prop} {U I J : Type} (A : Safe ok U)
variable [DecidableEq I] [DecidableEq J] {F : Type v} [CommRing F] [LE F] [DecidableLE F]
  {γ R : F} {d B : Nat} (N : Network K J I) (s : I → F)

section
variable (d : Nat) (X : (U → K) → List J → K) (ins : ∀ w, A.Has (fun x => X x w))
  (safe : Allowed ok N.gates)
include ins safe
def scan_layers (n : Nat) :
    A.Builds (2*((List.range n).map fun j => (WeightedScan.keys N s d j).length * N.cost).sum)
      (fun B => ∀ w z, B.Has (fun x => WeightedScan.layer N s d (X x) n w z)) := by
  match n with
  | 0 => exact ⟨A,Nat.le_add_right ..,A.self,fun _ z => ins z⟩
  | n+1 =>
    obtain ⟨B,hb,ab,b⟩ := scan_layers n
    let l := WeightedScan.keys N s d n
    let Y := fun x (q : List I × List J) j =>
      WeightedScan.layer N s d (X x) n q.1 (j::q.2)
    obtain ⟨D,hd,bd,h⟩ := B.calls l N Y (fun _ _ _ => b _ _) safe
    refine ⟨D,?_,thenKeep ab bd,?_⟩
    · rw [List.range_succ,List.map_append,List.sum_append,List.map_singleton,
        List.sum_singleton,Nat.mul_add]
      unfold l at hd
      omega
    · intro w z
      simp only [WeightedScan.layer,WeightedScan.next]
      cases w.getLast? with
      | none => exact D.nil
      | some i => exact D.look l (fun x q => N.eval (Y x q)) h (w.dropLast,z) i

def scan (i : Nat) :
    A.Builds (2 * costStart N s d)
      (fun B => ∀ w, B.Has (fun x => runStart N s d (X x) i w)) := by
  obtain ⟨B,hb,ab,b⟩ := A.scan_layers N s d (fun x z => X x (turn (d-i) z))
    (fun t => ins _) safe d
  exact ⟨B,hb,ab,fun w => b (turn i w) []⟩


end

variable (c : Code K γ R d) (safe : Allowed ok N.gates) (dec : Decoders ok c)

omit [DecidableLE F] in
include dec in
def decoder (good : Nat → Bool)
    (Y : (U → K) → Symbol d c.D → K) (ready : ∀ i, A.Has (fun x => Y x i)) :
    A.Builds (2*(c.w*(symbols d c.D).size*2))
      (fun B => ∀ j, B.Has (fun x => decode (c.C good) good (Y x) j)) := by
  obtain ⟨L,clean,price,eq⟩ := dec good
  obtain ⟨B,h,ab,out⟩ := A.call L Y ready clean
  refine ⟨B,Nat.le_trans h (Nat.add_le_add_left price _),ab,?_⟩
  intro j
  have hit := out j
  simp only [eq] at hit
  exact hit

include safe dec

def packet (X : (U → K) → Fin c.w → List J → K)
    (ins : ∀ j w, A.Has (fun x => X x j w)) :
    let rows := requested s N.outputs.entries γ d
    let budget := batchCost c.E (positions N.inputs.entries d).size rows.length (costStart N s d)
    A.Builds (2*budget) (fun B => ∀ w ∈ rows, ∀ i,
      B.Has (fun x => oneBatch N s c (X x) w i)) := by
  let rows := requested s N.outputs.entries γ d
  let cols := positions N.inputs.entries d
  let enc (x : U → K) (j : Position N.inputs.entries d) :=
    c.E.eval (fun i => X x i j.val)
  obtain ⟨B,hb,ab,b⟩ := A.repeatCalls cols.entries c.E.cost enc
    (fun j _ V av => Safe.adder V c.E (fun x i => X x i j.val) (fun i => av _ (ins i j.val)))
  let input (x : U → K) (p : Symbol d c.D) :=
    PacketRecovery.extend N.inputs.entries d (fun i => enc x i p)
  have data (p : Symbol d c.D) (w : List J) : B.Has (fun x => input x p w) := by
    unfold input PacketRecovery.extend
    by_cases h : w ∈ WeightedRows.words N.inputs.entries d
    · simp only [dite_eq_left h]
      exact b _ (cols.covers _) _
    · simp only [dite_eq_right h]
      exact B.nil
  let scans (x : U → K) (p : Symbol d c.D) := runStart N s d (input x p) p.1.val
  obtain ⟨H,hh,bh,h⟩ := B.repeatCalls (symbols d c.D).entries (costStart N s d) scans
    (fun p _ V bv => Safe.scan V N s d (fun x => input x p)
      (fun w => bv _ (data p w)) safe p.1.val)
  let Y (x : U → K) w := decode (c.C (mask s w)) (mask s w) (fun p => scans x p w)
  obtain ⟨D,hd,hd',out⟩ := H.repeatCalls rows (c.w*(symbols d c.D).size*2) Y
    (fun w _ V hv => Safe.decoder V c dec (mask s w) (fun x p => scans x p w)
      (fun p => hv _ (h p ((symbols d c.D).covers _) w)))
  refine ⟨D,?_,thenKeep ab (thenKeep bh hd'),?_⟩
  · change D.N.cost ≤ A.N.cost + 2*(cols.entries.length*c.E.cost +
      (symbols d c.D).entries.length * costStart N s d +
      rows.length*c.w*(symbols d c.D).size*2)
    rw [Nat.mul_assoc rows.length,Nat.mul_assoc rows.length]
    omega
  · intro w hw i
    simp only [oneBatch,PacketRecovery.run_eq]
    exact out w hw i


open ScanCost WeightedRows
attribute [local instance] Semiring.natCast
variable (X : (U → K) → Fin B → List J → K) (ins : ∀ i w, A.Has (fun x => X x i w))
include ins

def batches :
    A.Builds (2*allCost N s c B)
      (fun D => ∀ i w, D.Has (fun x => allBatches N s c (X x) i w)) := by
  let rows := requested s N.outputs.entries γ d
  let budget := batchCost c.E (positions N.inputs.entries d).size rows.length (costStart N s d)
  let Y (x : U → K) (k : Nat) (p : {w // w ∈ rows} × Fin c.w) :=
    oneBatch N s c (block (X x) k) p.1.val p.2
  have one (k : Nat) (_ : k ∈ List.range (cutoff B c.w)) (V : Safe ok U) (av : A.Keeps V) :
      V.Builds (2*budget) (fun D => ∀ p, D.Has (fun x => Y x k p)) := by
    have input (i : Fin c.w) (w : List J) : V.Has (fun x => block (X x) k i w) := by
      by_cases h : k*c.w + i.val < B
      · simp only [block,dite_eq_left h]
        exact av _ (ins _ _)
      · simp only [block,dite_eq_right h]
        exact V.nil
    obtain ⟨D,hd,vd,out⟩ := V.packet N s c safe dec (fun x => block (X x) k) input
    exact ⟨D,hd,vd,fun p => out _ p.1.property p.2⟩
  obtain ⟨D,hd,ad,h⟩ := A.repeatCalls _ budget Y one
  rw [List.length_range] at hd
  refine ⟨D,hd,ad,?_⟩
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
  simp only [eq]
  by_cases hit : w ∈ rows
  · have keep (x : U → K) : lookup w [] (rows.map fun u => (u,table x u)) = table x w :=
      lookup_map _ (table x) _ hit
    have get (x : U → K) : lookup j 0 (table x w) = oneBatch N s c (block (X x) k) w j :=
      lookup_map _ (oneBatch N s c (block (X x) k) w) _ (List.mem_finRange _)
    simp only [keep,get]
    exact h k hk (⟨w,hit⟩,j)
  · have no (x : U → K) := miss rows (table x) w hit []
    simp only [no,lookup]
    exact D.nil

def cutoff_scan :
    A.Builds (2*Cutoff.cost s γ N c B)
      (fun D => ∀ i w, D.Has (fun x => Cutoff.evaluate s γ N c (X x) i w)) := by
  by_cases e : d = 1
  · obtain ⟨D,hd,ad,h⟩ := A.calls (List.finRange B) N
      (fun x i j => X x i [j]) (fun _ _ _ => ins _ _) safe
    rw [List.length_finRange,Nat.mul_comm B] at hd
    rw [Cutoff.cost,ite_eq_left e]
    refine ⟨D,hd,ad,?_⟩
    intro i w
    simp only [Cutoff.evaluate,ite_eq_left e,Cutoff.direct]
    cases w with
    | nil => exact D.nil
    | cons j l =>
      cases l with
      | nil => exact D.look _ (fun x i => N.eval (fun j => X x i [j])) h i j
      | cons => exact D.nil
  · obtain ⟨D,hd,ad,yes⟩ := A.batches N (Cutoff.score s γ true) c safe dec X ins
    obtain ⟨E,he,de,no⟩ := D.batches N (Cutoff.score s γ false) c safe dec X (fun i w => ad _ (ins i w))
    rw [Cutoff.cost,ite_eq_right e]
    refine ⟨E,by omega,thenKeep ad de,?_⟩
    intro i w
    simp only [Cutoff.evaluate,ite_eq_right e]
    by_cases high : (d:F)*γ ≤ value (Cutoff.score s γ true) w
    · simp only [ite_eq_left high]
      exact de _ (yes i w)
    · simp only [ite_eq_right high]
      exact no i w

end Safe
end ThinMatmul.Addressed
