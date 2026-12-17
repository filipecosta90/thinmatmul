import ThinMatmul.PackedBranchNormalize

/-!
# The routed batch in canonical coordinates

Rounding is per root. The returning reader dimension is the product
of its true class and index lengths times the untouched reserve.
Mixed-reader vanishing is inherited by the entire batch.
-/
namespace ThinMatmul.PackedBranch.Parallel
open Lean.Grind ThinMatmul.MultiTensor
open ThinMatmul.ReaderSwap (p rounded mult)
open ThinMatmul.PackedHistory (Active Batch Rank)
open ThinMatmul.PackedRestriction (Siblings)
universe u
variable {K : Type u} [CommRing K] {s : Bool} {n a b c r Q V : Nat}
  {R : Type} [DecidableEq R] {t : Batch}

def capacity (s : Bool) (n w : Nat) := (n+1)*p s n*w
def cash (s q : Bool) (n w : Nat) := (n+1)*rounded s n w*mult s q n

noncomputable section
open scoped Classical

def before (K : Type u) [CommRing K] (s : Bool) (hn : 0 < n)
    (a b r : Nat) (w : Fin t.s → Nat) :
    Stack (product K t.s (fun i => parent K s hn (w i) a b r))
      (List.ofFn (fun i => capacity s n (w i))).prod (MultiState.parent t.s a b r).active :=
  Stack.assemble _ (fun i => atom K a (b+r) 0 false (reserve s hn (w i))
    (reserve_nd ..) (reserve_mem hn) (reserve_len ..))

def after (K : Type u) [CommRing K] (s : Bool) (n a b c : Nat)
    (w : Fin t.s → Nat) (A : Active R t) (j : Rank t) :
    Stack (outcome (fun i q => offspring K s q n (rounded s n (w i)) a b c) (Split.bits A j))
      (List.ofFn (fun i => cash s (Split.bits A j i) n (w i))).prod
      (MultiState.child a b c (A.labels j)).active := by
  apply Stack.assemble
  intro i
  have eq : (MultiState.child a b c (A.labels j)).active i = packetShape a b c (Split.bits A j i) := by
    by_cases h : A.labels j i = 3 <;> simp [MultiState.child,MultiState.Block.active,
      Interpolate.sourceLength,Interpolate.targetLength,packetShape,Split.bits,h]
  rw [eq]
  exact atom K a b c (Split.bits A j i) (marks s _ n (rounded s n (w i)))
    (marks_nd ..) (fun _ => mem_pair (List.mem_finRange _) (List.mem_finRange _))
    (marks_count (ReaderSwap.ready_rounded s n (w i)) _)

def canonical (S : Split K (n+1) (p s n) a b c r) (hn : 0 < n)
    (I Q : Nat) (A : Active R t) (w : Fin t.s → Nat)
    (room : Q*(List.ofFn (fun i => capacity s n (w i))).prod ≤ V) :
    Siblings (BatchCanonical.roots K I V t.s a b r)
      (fun j => Stack.base K I (Q*(List.ofFn (fun i => cash s (Split.bits A j i) n (w i))).prod)
        (MultiState.child a b c (A.labels j))) := by
  let g := (ranked A (fun i => S.routed hn (w i))).keep (C:=PackedBranch.reserve K I Q)
    (PackedBranch.reserve_nd I Q)
  exact (g.prepend ((before (t:=t) K s hn a b r w).take I room)).post
    (fun j => (after K s n a b c w A j).flatten I Q)

def configurations {u l : Nat} (S : Split K (n+1) (p s n) a b c r) (hn : 0 < n)
    (I U Q W : Nat) (A : Active R t) (w : Fin t.s → Nat)
    (room : Q*(List.ofFn (fun i => capacity s n (w i))).prod ≤ V)
    (π : MultiState.Split u t.s l) (rest : Fin l → MultiState.Shape) :
    Siblings ((π.config I U V W (MultiState.parent t.s a b r) rest).tensor K)
      (fun j => (π.config I U (Q*(List.ofFn (fun i => cash s (Split.bits A j i) n (w i))).prod)
        W (MultiState.child a b c (A.labels j)) rest).tensor K) := by
  let g := (canonical S hn I Q A w room).keep (C:=MultiState.remaining K U W rest)
    (MultiState.remaining_nd U W rest)
  exact (g.prepend (π.isolate (MultiState.parent t.s a b r) rest I U V W)).post
    (fun j => π.restore (MultiState.child a b c (A.labels j)) rest I U _ W)

end
end ThinMatmul.PackedBranch.Parallel
