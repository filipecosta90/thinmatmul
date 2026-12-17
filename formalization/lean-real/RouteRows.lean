import RouteJob
import ThinMatmul.PackedBranchWired
namespace ThinMatmul.PackedBranch.Parallel
open Lean.Grind ThinMatmul.MultiTensor
open ReaderSwap (p Digit rounded)
open PackedHistory (Batch Active Rank)
universe u
variable {K : Type u} [CommRing K] {l n a b c r : Nat} {s : Bool}


def packX : (l : Nat) → {T : Fin l → Tensor K} → (∀ i, (T i).X) → (product K l T).X
  | 0,_,_ => ()
  | l+1,T,x => (x 0, packX l (T:=fun i => T i.succ) (fun i => x i.succ))

theorem batch_left {T : Fin l → Tensor K} {D : Fin l → Bool → Tensor K}
    (f : ∀ i, Fork (T i) (D i)) (q : Fin l → Bool)
    (x : ∀ i, (D i (q i)).X) (y : ∀ i, (T i).X) :
    (batch l f q).maps.left (packX l (T:=fun i => D i (q i)) x) (packX l (T:=T) y) =
      (List.ofFn (fun i => ((f i).step (q i)).maps.left (x i) (y i))).prod := by
  induction l with
  | zero => rw [List.ofFn_zero,List.prod_nil]; rfl
  | succ l ih =>
    rw [List.ofFn_succ,List.prod_cons]
    exact congrArg (fun t => ((f 0).step (q 0)).maps.left (x 0) (y 0) * t)
      (ih (fun i => f i.succ) (fun i => q i.succ) (fun i => x i.succ) (fun i => y i.succ))


def packY : (l : Nat) → {T : Fin l → Tensor K} → (∀ i, (T i).Y) → (product K l T).Y
  | 0,_,_ => ()
  | l+1,T,x => (x 0, packY l (T:=fun i => T i.succ) (fun i => x i.succ))

theorem batch_right {T : Fin l → Tensor K} {D : Fin l → Bool → Tensor K}
    (f : ∀ i, Fork (T i) (D i)) (q : Fin l → Bool)
    (x : ∀ i, (D i (q i)).Y) (y : ∀ i, (T i).Y) :
    (batch l f q).maps.right (packY l (T:=fun i => D i (q i)) x) (packY l (T:=T) y) =
      (List.ofFn (fun i => ((f i).step (q i)).maps.right (x i) (y i))).prod := by
  induction l with
  | zero => rw [List.ofFn_zero,List.prod_nil]; rfl
  | succ l ih =>
    rw [List.ofFn_succ,List.prod_cons]
    exact congrArg (fun t => ((f 0).step (q 0)).maps.right (x 0) (y 0) * t)
      (ih (fun i => f i.succ) (fun i => q i.succ) (fun i => x i.succ) (fun i => y i.succ))


def packZ : (l : Nat) → {T : Fin l → Tensor K} → (∀ i, (T i).Z) → (product K l T).Z
  | 0,_,_ => ()
  | l+1,T,x => (x 0, packZ l (T:=fun i => T i.succ) (fun i => x i.succ))

theorem batch_out {T : Fin l → Tensor K} {D : Fin l → Bool → Tensor K}
    (f : ∀ i, Fork (T i) (D i)) (q : Fin l → Bool)
    (x : ∀ i, (D i (q i)).Z) (y : ∀ i, (T i).Z) :
    (batch l f q).maps.out (packZ l (T:=fun i => D i (q i)) x) (packZ l (T:=T) y) =
      (List.ofFn (fun i => ((f i).step (q i)).maps.out (x i) (y i))).prod := by
  induction l with
  | zero => rw [List.ofFn_zero,List.prod_nil]; rfl
  | succ l ih =>
    rw [List.ofFn_succ,List.prod_cons]
    exact congrArg (fun t => ((f 0).step (q 0)).maps.out (x 0) (y 0) * t)
      (ih (fun i => f i.succ) (fun i => q i.succ) (fun i => x i.succ) (fun i => y i.succ))

namespace Split
open ReaderSwap
variable {R : Type} [DecidableEq R] {t : Batch}
  (S : Split K (n+1) (p s n) a b c r) (hn : 0 < n)
  (w : Fin t.s → Nat) (A : Active R t) (j : Rank t)


theorem ranked_right (x : ∀ i, Fin (if Split.bits A j i then c+a else b) ×
    Mark s (Split.bits A j i) n (rounded s n (w i))) (k : Fin t.s → Fin (b+r))
    (z : ∀ i, Digit s n × Fin (w i)) :
    ((ranked A (fun i => S.routed hn (w i))).step j).maps.right
      (packY t.s (T:=fun i => offspring K s (Split.bits A j i) n (rounded s n (w i)) a b c) x)
      (packY t.s (T:=fun i => parent K s hn (w i) a b r) (fun i => (k i,z i))) =
    (List.ofFn (fun i =>
        let q := Split.bits A j i
        let ready := ReaderSwap.ready_rounded s n (w i)
        let cut := (ReaderSwap.round_loss hn s (w i)).1
        let u := posted ready q (x i)
        column hn ready cut (fun t => classInput hn (delta t))
          (value (S.put q u.1)) u.2 (k i) (z i))).prod := by
  refine (batch_right (fun i => S.routed hn (w i)) (Split.bits A j) x
    (fun i => (k i,z i))).trans ?_
  congr 2
  funext i
  exact S.wired_right hn (ReaderSwap.ready_rounded s n (w i))
    (ReaderSwap.round_loss hn s (w i)).1 (Split.bits A j i) (x i) (k i) (z i)


theorem ranked_out (x : ∀ i, Fin (if Split.bits A j i then c else b+a) ×
    Mark s (Split.bits A j i) n (rounded s n (w i))) (k : Fin t.s → Fin (b+r+a))
    (z : ∀ i, Digit s n × Fin (w i)) :
    ((ranked A (fun i => S.routed hn (w i))).step j).maps.out
      (packZ t.s (T:=fun i => offspring K s (Split.bits A j i) n (rounded s n (w i)) a b c) x)
      (packZ t.s (T:=fun i => parent K s hn (w i) a b r) (fun i => (k i,z i))) =
    (List.ofFn (fun i =>
        let q := Split.bits A j i
        let ready := ReaderSwap.ready_rounded s n (w i)
        let cut := (ReaderSwap.round_loss hn s (w i)).1
        let u := posted ready q (x i)
        column hn ready cut (fun t => classOutput hn (delta t))
          (fun t => S.get q u.1 (unit t)) u.2 (k i) (z i))).prod := by
  refine (batch_out (fun i => S.routed hn (w i)) (Split.bits A j) x
    (fun i => (k i,z i))).trans ?_
  congr 2
  funext i
  exact S.wired_out hn (ReaderSwap.ready_rounded s n (w i))
    (ReaderSwap.round_loss hn s (w i)).1 (Split.bits A j i) (x i) (k i) (z i)

end Split
end ThinMatmul.PackedBranch.Parallel
