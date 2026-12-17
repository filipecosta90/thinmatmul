import RawMany
import RawCast

/-! The lookup recurrence explores one branch. An absent key returns
the bank's zero port. Hits forward the stored address. -/
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 4400
namespace ThinMatmul.RawPort
open Lean.Grind Transpose GroupedRect Addressed PacketRecovery
open BoundedBank (Allowed)
universe w
variable {K : Type w} [Lean.Grind.CommRing K] {ok : K → Prop}
  {I J L O T : Type} {p q r z u v : ℕ}
  {A B C : Safe ok I}

def read (A : Safe ok I) {D : Type} [DecidableEq T]
    (l : List D) (key : D → T) (Y : (I → K) → D → J → K)
    (ready : ∀ i ∈ l, ∀ j, A.Has (fun x => Y x i j)) (k : T) (j : J)
    (start : State A p) (table : ∀ i h, Read (ready i h j).val p) :
    Read (A.read l key Y ready k j).val (p+(l.length+1)) := by
  match l with
  | [] => rw [Safe.read]; exact start.zero.spend 1
  | i::l =>
    rw [Safe.read,List.length_cons]
    by_cases e : key i = k
    · simp only [e,↓reduceDIte]
      rw [mpr_val _ _ (by simp [ScanCircuit.lookup, *])]
      exact ((table i List.mem_cons_self).spend 1).widen (q:=p+(l.length+1+1)) (by omega)
    · simp only [e,↓reduceDIte]
      rw [mpr_val _ _ (by simp [ScanCircuit.lookup, *])]
      exact ((read A l key Y (fun t ht => ready t (List.mem_cons_of_mem _ ht)) k j
        start (fun t ht => table t (List.mem_cons_of_mem _ ht))).spend 1).widen (q:=p+(l.length+1+1)) (by omega)

def look (A : Safe ok I) [DecidableEq T] (l : List T) (Y : (I → K) → T → J → K)
    (ready : ∀ i ∈ l, ∀ j, A.Has (fun x => Y x i j)) (k : T) (j : J)
    (start : State A p) (table : ∀ i h, Read (ready i h j).val p) :
    Read (A.look l Y ready k j).val (p+(l.length+1)) := by
  match l with
  | [] => rw [Safe.look]; exact start.zero.spend 1
  | i::l =>
    rw [Safe.look,List.length_cons]
    by_cases e : i = k
    · subst i
      simp only [↓reduceDIte]
      rw [mpr_val _ _ (by simp [ScanCircuit.lookup, *])]
      exact ((table k List.mem_cons_self).spend 1).widen (q:=p+(l.length+1+1)) (by omega)
    · simp only [e,↓reduceDIte]
      rw [mpr_val _ _ (by simp [ScanCircuit.lookup, *])]
      exact ((look A l Y (fun t ht => ready t (List.mem_cons_of_mem _ ht)) k j
        start (fun t ht => table t (List.mem_cons_of_mem _ ht))).spend 1).widen (q:=p+(l.length+1+1)) (by omega)

end ThinMatmul.RawPort
