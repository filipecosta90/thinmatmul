import ThinMatmul.GroupedRectPacket

/-! Batch padding, both cutoff signs, and the direct power-one case. -/
namespace ThinMatmul.GroupedRect.Bank
open Lean.Grind Std Transpose ScanCircuit WeightedScan ScanCost WeightedRows
open PacketRecovery (block positions batchCost batch_lt)
attribute [local instance] Semiring.natCast
universe w v
variable {K : Type w} [CommRing K] {U I J T : Type} (A : Bank K U)

theorem miss {V : Type w} [DecidableEq T] (l : List T) (Y : T → V)
    (k : T) (absent : k ∉ l) (fallback : V) :
    lookup k fallback (l.map (fun i => (i,Y i))) = fallback := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have h : i ≠ k := by rintro rfl; exact absent List.mem_cons_self
    rw [List.map_cons,lookup,ite_eq_right h]
    exact ih (fun e => absent (List.mem_cons_of_mem _ e))

variable [DecidableEq I] [DecidableEq J] {F : Type v} [CommRing F] [LE F] [DecidableLE F]
  {γ R : F} {d B : Nat} (N : Network K J I) (s : I → F) (c : Code K γ R d)
  (X : (U → K) → Fin B → List J → K) (ins : ∀ i w, A.Has (fun x => X x i w))

include ins in
theorem batches :
    A.Builds (2*allCost N s c B)
      (fun D => ∀ i w, D.Has (fun x => allBatches N s c (X x) i w)) := by
  let rows := requested s N.outputs.entries γ d
  let budget := batchCost c.E (positions N.inputs.entries d).size rows.length (costStart N s d)
  let Y (x : U → K) (k : Nat) (p : {w // w ∈ rows} × Fin c.w) :=
    oneBatch N s c (block (X x) k) p.1.val p.2
  have one (k : Nat) (_ : k ∈ List.range (cutoff B c.w)) (V : Bank K U) (av : A.Keeps V) :
      V.Builds (2*budget) (fun D => ∀ p, D.Has (fun x => Y x k p)) := by
    have input (i : Fin c.w) (w : List J) : V.Has (fun x => block (X x) k i w) := by
      by_cases h : k*c.w + i.val < B
      · simp only [block,dite_eq_left h]
        exact av _ (ins _ _)
      · simp only [block,dite_eq_right h]
        exact V.nil
    obtain ⟨D,hd,vd,out⟩ := V.packet N s c (fun x => block (X x) k) input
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

include ins in
theorem cutoff_scan :
    A.Builds (2*Cutoff.cost s γ N c B)
      (fun D => ∀ i w, D.Has (fun x => Cutoff.evaluate s γ N c (X x) i w)) := by
  by_cases e : d = 1
  · obtain ⟨D,hd,ad,h⟩ := A.calls (List.finRange B) N
      (fun x i j => X x i [j]) (fun _ _ _ => ins _ _)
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
  · obtain ⟨D,hd,ad,yes⟩ := A.batches N (Cutoff.score s γ true) c X ins
    obtain ⟨E,he,de,no⟩ := D.batches N (Cutoff.score s γ false) c X (fun i w => ad _ (ins i w))
    rw [Cutoff.cost,ite_eq_right e]
    refine ⟨E,by omega,thenKeep ad de,?_⟩
    intro i w
    simp only [Cutoff.evaluate,ite_eq_right e]
    by_cases high : (d:F)*γ ≤ value (Cutoff.score s γ true) w
    · simp only [ite_eq_left high]
      exact de _ (yes i w)
    · simp only [ite_eq_right high]
      exact no i w

end ThinMatmul.GroupedRect.Bank
