import ThinMatmul.PackedRestrictionDecode
import ThinMatmul.ReaderPolicyExact

/-!
The branch construction numbers the roots by Fin s. The window
controller addresses them by their natural indices. Forgetting the
upper bound preserves the lexicographic order and every decision
of the adaptive policy.
-/
namespace ThinMatmul.PackedLink
open PackedHistory
variable {s : Nat} {b : Batch} {bs : List Batch}

def active (A : Active (Fin s) b) : Active Nat b where
  roots := A.roots.map Fin.val
  distinct := List.Pairwise.map _ (fun _ _ ne eq => ne (Fin.ext eq)) A.distinct
  size := by simp [A.size]

theorem map_subsets {I J : Type} (f : I → J) (l : List I) (k : Nat) :
    subsets (l.map f) k = (subsets l k).map (List.map f) := by
  induction l generalizing k with
  | nil => cases k <;> rfl
  | cons a l ih =>
    cases k with
    | zero => rfl
    | succ k => simp [subsets,ih,Function.comp_def]

theorem exchange (A : Active (Fin s) b) (r : Rank b) :
    (active A).exchange r = (A.exchange r).map Fin.val := by
  have e := congrArg (fun l => l[r.val]?) (map_subsets Fin.val A.roots b.k)
  have h : r.val < (subsets (A.roots.map Fin.val) b.k).length :=
    by change _ < (subsets (active A).roots b.k).length; rw [(active A).size_eq]; exact r.isLt
  have k : r.val < (subsets A.roots b.k).length := by rw [A.size_eq]; exact r.isLt
  simp only [List.getElem?_eq_getElem h,List.getElem?_map,List.getElem?_eq_getElem k,
    Option.map_some,Option.some.injEq] at e
  exact e

theorem root (A : Active (Fin s) b) (i : Fin b.s) : (active A).root i = (A.root i).val := by
  simp [Active.root,active]

theorem val_mem (j : Fin s) (l : List (Fin s)) : j.val ∈ l.map Fin.val ↔ j ∈ l := by
  rw [List.mem_map]
  exact ⟨fun ⟨i,h,e⟩ => Fin.ext e ▸ h,fun h => ⟨j,h,rfl⟩⟩

theorem labels (A : Active (Fin s) b) (r : Rank b) : (active A).labels r = A.labels r := by
  funext i
  simp only [Active.labels,root,exchange,val_mem]

def back (s : Nat) (u : List Nat) :=
  u.filterMap fun n => if h : n < s then some (⟨n,h⟩ : Fin s) else none

theorem back_map (u : List (Fin s)) : back s (u.map Fin.val) = u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    simp [back] at ih ⊢
    exact ih

def natural : {bs : List Batch} → Policy (Fin s) bs → Policy Nat bs
  | [], _ => ()
  | _::_, (A,P) => (active A,fun u => natural (P (back s u)))

theorem step (A : Active (Fin s) b) (P : List (Fin s) → Policy (Fin s) bs) (r : Rank b) :
    (natural (bs:=b::bs) (A,P)).2 ((active A).exchange r) = natural (P (A.exchange r)) := by
  change natural (P (back s ((active A).exchange r))) = _
  rw [exchange,back_map]

theorem execute_nat (P : Policy (Fin s) bs) (w : History bs) :
    execute (natural P) w = (execute P w).map (List.map Fin.val) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨A,P⟩ := P
    obtain ⟨r,w⟩ := w
    rw [natural,execute,exchange,back_map,ih]; rfl

def frame (f : ReaderPolicy.Frame (Fin s)) : ReaderPolicy.Frame Nat :=
  ⟨f.prefixSets.map (List.map Fin.val),f.batch,f.roots.map Fin.val⟩

theorem ideal_nat (P : Policy (Fin s) bs) (w : History bs) (u : List (List (Fin s))) (t : Nat) :
    ReaderPolicy.ideal (natural P) w (u.map (List.map Fin.val)) t =
      (ReaderPolicy.ideal P w u t).map frame := by
  induction bs generalizing u t with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨A,P⟩ := P
    obtain ⟨r,w⟩ := w
    cases t with
    | zero => rfl
    | succ t =>
      rw [natural,ReaderPolicy.ideal,exchange,back_map,ReaderPolicy.ideal,← ih,
        List.map_append,List.map_singleton]

theorem observed_nat (a : Fin 3) (P : Policy (Fin s) bs) (w : History bs) :
    PackedRestriction.observed a (natural P) w = PackedRestriction.observed a P w := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨A,P⟩ := P
    obtain ⟨r,w⟩ := w
    simp only [natural,PackedRestriction.observed,labels,exchange,back_map,ih]

theorem locate_nat (B : Nat) (a : Fin 3) (P : Policy (Fin s) bs)
    (x : History bs × PackedRestriction.Dot) :
    PackedRestriction.locate B a (natural P) x = PackedRestriction.locate B a P x := by
  simp only [PackedRestriction.locate,observed_nat]

theorem recover_nat {B : Nat} (hb : 4 ≤ B) (a : Fin 3) (P : Policy (Fin s) bs)
    (x : History bs × PackedRestriction.Dot) :
    PackedRestriction.recover B a (natural P) (PackedRestriction.locate B a P x) = some x := by
  rw [← locate_nat]
  exact PackedRestriction.recover_correct hb _ _ _

end ThinMatmul.PackedLink
