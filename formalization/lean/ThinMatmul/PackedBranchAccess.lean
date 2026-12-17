import ThinMatmul.PackedBranchExchange
import ThinMatmul.PackedBranchConfig

/-!
# Flattening a product of independently routed dots

Each polynomial factor has a dot joining its two readers. The
coordinates in different factors may have unrelated types. Flatten
them in root order using their full schedules, allowing zero lengths.
-/
namespace ThinMatmul.PackedBranch.Parallel
open Lean.Grind ThinMatmul.MultiTensor
open ThinMatmul.PackedDigit (cross cross_nodup)
open ThinMatmul.Copies (combine major minor)
universe u
variable {I J : Type} {s a v w : Nat}

structure AtomAccess (l : List I) (v a : Nat) where
  tag : I → Fin v
  degree : I → Nat
  bound : ∀ i, degree i < a
  cover : ∀ i, i ∈ l
  onto : ∀ j : Fin v, ∀ k, k < a → ∃ i, tag i = j ∧ degree i = k

structure Access (l : List I) (v : Nat) (a : Fin s → Nat) where
  tag : I → Fin v
  degree : I → Fin s → Nat
  bound : ∀ i h, degree i h < a h
  cover : ∀ i, i ∈ l
  onto : ∀ j : Fin v, ∀ k : Fin s → Nat, (∀ h, k h < a h) → ∃ i, tag i = j ∧ degree i = k

def Access.nil (a : Fin 0 → Nat) : Access [()] 1 a where
  tag _ := 0
  degree _ := Fin.elim0
  bound _ h := Fin.elim0 h
  cover _ := by simp
  onto j _ _ := ⟨(),Fin.ext (by omega),funext (fun h => Fin.elim0 h)⟩

theorem factor_index (j : Fin (v*w)) : ∃ x : Fin v, ∃ y : Fin w, combine x y = j := by
  have pw : 0 < w := by
    by_cases h : w = 0
    · simp [h] at j; exact Fin.elim0 j
    · omega
  exact ⟨major pw j,minor pw j,Copies.join_split pw _⟩

def Access.cons {l : List I} {r : List J} (a : Fin (s+1) → Nat)
    (x : AtomAccess l v (a 0)) (y : Access r w (fun i => a i.succ)) :
    Access (cross l r) (v*w) a where
  tag z := combine (x.tag z.1) (y.tag z.2)
  degree z := Fin.cases (x.degree z.1) (y.degree z.2)
  bound z := Fin.cases (x.bound z.1) (y.bound z.2)
  cover z := mem_pair (x.cover z.1) (y.cover z.2)
  onto j f ok := by
    obtain ⟨j₁,j₂,rfl⟩ := factor_index j
    obtain ⟨i,e,g⟩ := x.onto j₁ _ (ok 0)
    obtain ⟨k,d,h⟩ := y.onto j₂ (fun t => f t.succ) (fun t => ok _)
    exact ⟨(i,k),by simp [e,d],funext (Fin.cases g (fun t => congrFun h t))⟩

def degreeAccess (a : Nat) :
    AtomAccess (cross (List.finRange a) [()]) 1 a where
  tag _ := 0
  degree x := x.1.val
  bound x := x.1.isLt
  cover _ := mem_pair (List.mem_finRange _) (by simp)
  onto i k ok := ⟨(⟨k,ok⟩,()),Fin.ext (by omega),rfl⟩

def serial [DecidableEq I] (l : List I) (cover : ∀ i, i ∈ l) (eq : l.length = v)
    (i : I) : Fin v :=
  ⟨l.idxOf i,by rw [← eq]; exact List.idxOf_lt_length_of_mem (cover i)⟩

theorem serial_inj [DecidableEq I] {l : List I} {cover : ∀ i, i ∈ l} {eq : l.length = v} :
    Function.Injective (serial l cover eq) := by
  intro i j same
  have e : l.idxOf i = l.idxOf j := congrArg Fin.val same
  have h := List.getElem_idxOf (List.idxOf_lt_length_of_mem (cover i))
  rw [← h]
  simp only [e,List.getElem_idxOf]

def tagAccess [DecidableEq I] (a : Nat) (l : List I) (nd : l.Nodup)
    (cover : ∀ i, i ∈ l) (eq : l.length = v) :
    AtomAccess (cross (List.finRange a) l) v a where
  tag x := serial l cover eq x.2
  degree x := x.1.val
  bound x := x.1.isLt
  cover _ := mem_pair (List.mem_finRange _) (cover _)
  onto j k ok := by
    have h : j.val < l.length := eq.symm ▸ j.isLt
    refine ⟨(⟨k,ok⟩,l[j.val]),Fin.ext ?_,rfl⟩
    exact nd.getElem_inj.mp (List.getElem_idxOf (List.idxOf_lt_length_of_mem (cover l[j.val])))

end ThinMatmul.PackedBranch.Parallel
