import ThinMatmul.PackedBranchTarget

/-!
# The packed split with arbitrary other roots and dots

Each branch has exactly the exchange count of its ranked batch.
The other roots can be left at their actual positions for the next
adaptive choice, or sorted into a fixed prototype.
-/
namespace ThinMatmul.PackedBranch
open Lean.Grind ThinMatmul.MultiTensor ThinMatmul.MultiState ThinMatmul.Interpolate
open ThinMatmul.PackedHistory (Batch Active Rank)
open ThinMatmul.PackedRestriction (Siblings)
universe u
variable {K : Type u} [CommRing K] {R : Type} [DecidableEq R] {w : Batch}
  {I U V W D Q p a b c r s t : Nat}

theorem exchange_count (A : Active R w) (h : Rank w) :
    (List.ofFn (A.labels h)).count 3 = w.k := by
  have roots : List.ofFn A.root = A.roots := by
    apply List.ext_getElem
    · rw [List.length_ofFn,A.size]
    · intros; rw [List.getElem_ofFn]; rfl
  have enc : (List.ofFn (A.labels h)).map (fun j => some (decide (j = 3))) =
      PackedPool.marks A h := by
    rw [PackedPool.marks,← roots,List.map_ofFn,List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    simp only [Function.comp_apply,PackedHistory.Active.labels]
    split <;> simp_all
  rw [← PackedPool.marks_count A h,← enc,List.count_eq_countP,List.count_eq_countP,
    List.countP_map]
  congr 1

theorem ordinary_count (A : Active R w) (h : Rank w) :
    (List.ofFn (A.labels h)).count 0 = w.s-w.k := by
  rw [(BinaryBatch.binary_count (A.labels_binary h)).1,exchange_count]

noncomputable def prototype (w : Batch) := Classical.choose w.type_class

theorem prototype_spec (w : Batch) :
    BinaryBatch.Binary (prototype w) ∧ (List.ofFn (prototype w)).count 0 = w.s-w.k ∧
    (List.ofFn (prototype w)).count 3 = w.k ∧ (typeWords (prototype w)).length = w.M :=
  Classical.choose_spec w.type_class

theorem rearrangement (A : Active R w) (h : Rank w) :
    (List.ofFn (A.labels h)).Perm (List.ofFn (prototype w)) := by
  apply List.perm_iff_count.mpr
  intro j
  have zero {v : Labels w.s} (hv : BinaryBatch.Binary v) (h₀ : j ≠ 0) (h₃ : j ≠ 3) :
      (List.ofFn v).count j = 0 := by
    apply List.count_eq_zero_of_not_mem
    intro mem
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
    exact (hv i).elim h₀ h₃
  obtain ⟨bin,ord,exc,_⟩ := prototype_spec w
  by_cases h₀ : j = 0
  · rw [h₀,ordinary_count,ord]
  by_cases h₃ : j = 3
  · rw [h₃,exchange_count,exc]
  rw [zero (A.labels_binary h) h₀ h₃,zero bin h₀ h₃]

variable (L : BinaryBatch.Laws K p a b c r) (A : Active R w)
  (v : Rank w → Labels w.s)
  (order : ∀ h, (List.ofFn (A.labels h)).Perm (List.ofFn (v h)))
  (room : Q*(p+1)^w.s ≤ V) (fit : D ≤ Q*(p+2)^(w.s-w.k))

noncomputable section
open scoped Classical

def canonicalAt (I : Nat)
    (atRoot : Rank w → Fin w.s → Fin w.s)
    (ok : ∀ h, Reorders (atRoot h) ∧ A.labels h = v h ∘ atRoot h) :
    Siblings (BatchCanonical.roots K I V w.s a b r)
      (fun h => sorted K I D a b c (v h)) := by
  let g := (forks L A).keep (C:=reserve K I Q) (reserve_nd I Q)
  let f := g.prepend (take K I a b r room)
  apply f.post
  intro h
  exact give K I a b c (atRoot h) (ok h).1 (ok h).2
    (by rw [positions_size,ordinary_count]; exact fit)

def configurationsAt (I U W : Nat) (π : Split s w.s t) (rest : Fin t → MultiState.Shape)
    (atRoot : Rank w → Fin w.s → Fin w.s)
    (ok : ∀ h, Reorders (atRoot h) ∧ A.labels h = v h ∘ atRoot h) :
    Siblings ((π.config I U V W (parent w.s a b r) rest).tensor K)
      (fun h => (π.config I U D W (MultiState.child a b c (v h)) rest).tensor K) := by
  let f := (canonicalAt L A v room fit I atRoot ok).keep (C:=remaining K U W rest)
    (remaining_nd U W rest)
  exact (f.prepend (π.isolate (parent w.s a b r) rest I U V W)).post
    (fun h => π.restore (MultiState.child a b c (v h)) rest I U D W)

def configurations (I U W : Nat) (π : Split s w.s t) (rest : Fin t → MultiState.Shape) :
    Siblings ((π.config I U V W (parent w.s a b r) rest).tensor K)
      (fun h => (π.config I U D W (MultiState.child a b c (v h)) rest).tensor K) :=
  let e := fun h => reorder (v h) (A.labels h) (order h)
  configurationsAt L A v room fit I U W π rest (fun h => (e h).choose)
    (fun h => (e h).choose_spec)

def unsorted (I U W : Nat) (π : Split s w.s t) (rest : Fin t → MultiState.Shape) :
    Siblings ((π.config I U V W (parent w.s a b r) rest).tensor K)
      (fun h => (π.config I U D W (MultiState.child a b c (A.labels h)) rest).tensor K) :=
  configurationsAt L A A.labels room fit I U W π rest (fun _ => id)
    (fun _ => ⟨by simp [Reorders],rfl⟩)

def sortedStep (I U W : Nat) (π : Split s w.s t) (rest : Fin t → MultiState.Shape) :
    Siblings ((π.config I U V W (parent w.s a b r) rest).tensor K)
      (fun _ : Rank w => (π.config I U D W (MultiState.child a b c (prototype w)) rest).tensor K) :=
  configurations L A (fun _ => prototype w) (rearrangement A) room fit I U W π rest

end
end ThinMatmul.PackedBranch
