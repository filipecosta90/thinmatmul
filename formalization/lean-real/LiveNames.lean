import Adaptive
import LivePay
import LiveSeed

/-! Index the physical stacks with the same serial numbers as the
input and output of an actual routed split. -/
namespace ThinMatmul.LiveCap.Inventory
open Population (ell r)
open ThinMatmul.Dyadic (level Pair)
open PackedBranch (Job Shapes Dots Plan Layout Pooled returned inputs outputs events events_spec)
open PackedBranch.Parallel (Flow Relabel Frame Method)
open IntegralAlgebra (K)
open IntegralAlgebra.VectorBranch
open Adaptive (cfg)
section
variable {m n d s : ℕ} {hm : 0 < m} {jobs : List Job} {F G : Shapes s}
  {V W D : Dots} {q : Plan s jobs F G} {z : Adaptive} {j : Job}
open PackedBranch.Parallel (capacity cash Split Mark)
open ReaderSwap (Digit rounded width)
open PackedHistory (Rank)
variable {P : Type} {t b c v : ℕ}
open scoped Classical

def number {I : Type} [DecidableEq I] (xs : List I) (nd : xs.Nodup)
    (mem : ∀ i, i ∈ xs) (len : xs.length = v) : I ≃ Fin v :=
  { toFun := PackedBranch.Parallel.serial xs mem len
    invFun := fun j => xs[j.val]'(len.symm ▸ j.isLt)
    left_inv := fun i => List.getElem_idxOf (List.idxOf_lt_length_of_mem (mem i))
    right_inv := fun j => Fin.ext (nd.idxOf_getElem _ (len.symm ▸ j.isLt)) }

private theorem width_pos (i : Fin (b*c)) : 0 < c := by
  by_cases h : c = 0
  · simp [h] at i; exact Fin.elim0 i
  · omega

def combine {b c : ℕ} : Fin b × Fin c ≃ Fin (b*c) where
  toFun x := Copies.combine x.1 x.2
  invFun i := (Copies.major (width_pos i) i,Copies.minor (width_pos i) i)
  left_inv x := by
    apply Prod.ext
    · exact ((PackedBranch.Parallel.combine_same ..).mp (Copies.join_split (width_pos
        (Copies.combine x.1 x.2)) (Copies.combine x.1 x.2))).1
    · exact ((PackedBranch.Parallel.combine_same ..).mp (Copies.join_split (width_pos
        (Copies.combine x.1 x.2)) (Copies.combine x.1 x.2))).2
  right_inv i := Copies.join_split (width_pos i) i

def pair {I J : Type} (a : I ≃ Fin b) (d : J ≃ Fin c) : I × J ≃ Fin (b*c) :=
  (Equiv.prodCongr a d).trans combine

def detach {l r : ℕ} (π : MultiState.Split s l r) (Z : Fin s → Type) :
    ((i : Fin s) → Z i) ≃
      ((i : Fin l) → Z (π.pos (.inl i))) × ((i : Fin r) → Z (π.pos (.inr i))) :=
  let e : (Fin l ⊕ Fin r) ≃ Fin s := ⟨π.pos,π.read,π.at_pos,π.at_read⟩
  (Equiv.piCongrLeft Z e).symm.trans (Equiv.sumPiEquivProdPi _)

def distribute {I : Type} (A B : I → Type) :
    ((i : I) → A i × B i) ≃ ((i : I) → A i) × ((i : I) → B i) where
  toFun t := (fun i => (t i).1,fun i => (t i).2)
  invFun t i := (t.1 i,t.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

def tuple : (k : ℕ) → {Z : Fin k → Type} → {w : Fin k → ℕ} →
    (∀ i, Z i ≃ Fin (w i)) → ((i : Fin k) → Z i) ≃ Fin (List.ofFn w).prod
  | 0,Z,w,_ => by
    rw [List.ofFn_zero,List.prod_nil]
    exact ⟨fun _ => 0,fun _ i => Fin.elim0 i,fun _ => funext fun i => Fin.elim0 i,
      fun i => Subsingleton.elim _ _⟩
  | k+1,Z,w,f => by
    rw [List.ofFn_succ,List.prod_cons]
    let e : ((i : Fin (k+1)) → Z i) ≃ Z 0 × ((i : Fin k) → Z i.succ) :=
      ⟨fun x => (x 0,fun i => x i.succ),fun x => Fin.cases x.1 x.2,fun _ =>
        funext (Fin.cases rfl (fun _ => rfl)),fun _ => rfl⟩
    exact e.trans (pair (f 0) (tuple k (Z:=fun i => Z i.succ)
      (w:=fun i => w i.succ) (fun i => f i.succ)))

def live (u : Method (K hm) j) (w : ℕ) :
    Digit u.second u.n × Fin w ≃ Fin (capacity u.second u.n w) :=
  number _ (PackedBranch.Parallel.reserve_nd u.second u.pos w)
    (PackedBranch.Parallel.reserve_mem u.pos) (PackedBranch.Parallel.reserve_len ..)

def spent (u : Method (K hm) j) (q : Bool) (w : ℕ) :
    Mark u.second q u.n (rounded u.second u.n w) ≃ Fin (cash u.second q u.n w) :=
  number _ (PackedBranch.Parallel.marks_nd ..)
    (fun _ => MultiTensor.mem_pair (List.mem_finRange _) (List.mem_finRange _))
    (PackedBranch.Parallel.marks_count (ReaderSwap.ready_rounded u.second u.n w) q)

end
end ThinMatmul.LiveCap.Inventory
