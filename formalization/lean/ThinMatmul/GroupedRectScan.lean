import ThinMatmul.GroupedRectBankMany

/-! Compilation of a weighted scan. Each prefix/suffix key
contributes a single network, regardless of the number of reads. -/
namespace ThinMatmul.GroupedRect.Bank
open Lean.Grind Std Transpose ScanCircuit WeightedScan
universe w v
variable {K : Type w} [CommRing K] {U I J T : Type} (A : Bank K U)

theorem look [DecidableEq T] (l : List T) (Y : (U → K) → T → J → K)
    (ready : ∀ i ∈ l, ∀ j, A.Has (fun x => Y x i j)) (k : T) (j : J) :
    A.Has (fun x => lookup k (fun _ => 0) (l.map (fun i => (i,Y x i))) j) := by
  induction l with
  | nil => exact A.nil
  | cons i l ih =>
    by_cases e : i = k
    · simp only [List.map_cons,lookup,ite_eq_left e]
      exact ready i List.mem_cons_self j
    · simp only [List.map_cons,lookup,ite_eq_right e]
      exact ih (fun t ht => ready t (List.mem_cons_of_mem _ ht))

variable [DecidableEq I] [DecidableEq J] {F : Type v} [CommRing F] [LE F] [DecidableLE F]
  (N : Network K J I) (s : I → F) (d : Nat)
  (X : (U → K) → List J → K) (ins : ∀ w, A.Has (fun x => X x w))

include ins in
theorem scan_layers (n : Nat) :
    A.Builds (2*((List.range n).map fun j => (WeightedScan.keys N s d j).length * N.cost).sum)
      (fun B => ∀ w z, B.Has (fun x => WeightedScan.layer N s d (X x) n w z)) := by
  induction n with
  | zero => exact ⟨A,Nat.le_add_right ..,A.self,fun _ z => ins z⟩
  | succ n ih =>
    obtain ⟨B,hb,ab,b⟩ := ih
    let l := WeightedScan.keys N s d n
    let Y := fun x (q : List I × List J) j =>
      WeightedScan.layer N s d (X x) n q.1 (j::q.2)
    obtain ⟨D,hd,bd,h⟩ := B.calls l N Y (fun _ _ _ => b _ _)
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

include ins in
theorem scan (i : Nat) :
    A.Builds (2 * costStart N s d)
      (fun B => ∀ w, B.Has (fun x => runStart N s d (X x) i w)) := by
  obtain ⟨B,hb,ab,b⟩ := A.scan_layers N s d (fun x z => X x (turn (d-i) z))
    (fun t => ins _) d
  exact ⟨B,hb,ab,fun w => b (turn i w) []⟩

end ThinMatmul.GroupedRect.Bank
