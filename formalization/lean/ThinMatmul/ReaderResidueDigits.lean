import ThinMatmul.ReaderSwap

/-!
# One-digit neighbours in a reader window

The digit types may differ between positions. For a fixed move k
enumerate the alternative values of that digit only, and retain those
of grade one higher. The bound is independent of the tuple length.
-/

namespace ThinMatmul.ReaderResidue
open ThinMatmul.ReaderSwap

structure Digits (N m : Nat) where
  second : Fin m → Bool
  n : Fin m → Nat
  pos : ∀ i, 0 < n i
  small : ∀ i, n i + 1 ≤ 2*N

namespace Digits
variable {N m : Nat} (D : Digits N m)

abbrev Value (i : Fin m) := Digit (D.second i) (D.n i)
abbrev Labels := ∀ i, D.Value i

def gradeAt (x : D.Labels) (i : Fin m) := grade (D.second i) (x i).fst
def score (x : D.Labels) := ((List.finRange m).map (D.gradeAt x)).sum

def values (k : Fin m) : List (D.Value k) :=
  (List.finRange (width (D.second k) false (D.n k))).map (fun i => ⟨false,i⟩) ++
  (List.finRange (width (D.second k) true (D.n k))).map (fun i => ⟨true,i⟩)

theorem covers (k : Fin m) (x : D.Value k) : x ∈ D.values k := by
  obtain ⟨j,i⟩ := x
  cases j
  · exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩))
  · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩))

theorem value_count (k : Fin m) :
    (D.values k).length = p (D.second k) (D.n k) * (D.n k+1) := by
  simp only [values,List.length_append,List.length_map,List.length_finRange]
  exact sizes _ _

theorem alphabet (hN : 2 ≤ N) (k : Fin m) : (D.values k).length ≤ N^5 := by
  have h := D.small k
  have b := rows (D.second k) (D.n k)
  have hp : p (D.second k) (D.n k) ≤ 4*N := by unfold p; omega
  have e : 4 ≤ N^2 := Nat.pow_le_pow_left hN 2
  rw [value_count]
  apply Nat.le_trans (Nat.mul_le_mul hp h)
  apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_right N e) (Nat.mul_le_mul_right N hN))
  rw [← Nat.pow_succ,← Nat.pow_two,← Nat.pow_add]
  exact Nat.le_refl _

def replace (k : Fin m) (x : D.Labels) (v : D.Value k) : D.Labels :=
  fun i => if h : k = i then h ▸ v else x i

@[simp] theorem here (k : Fin m) (x : D.Labels) (v : D.Value k) :
    D.replace k x v k = v := by simp [replace]

theorem there (k : Fin m) (x : D.Labels) (v : D.Value k) (i : Fin m) (h : i ≠ k) :
    D.replace k x v i = x i := by simp [replace,Ne.symm h]

def near (k : Fin m) (x : D.Labels) : List D.Labels :=
  ((D.values k).map (D.replace k x)).filter fun y => decide (D.gradeAt y k = D.gradeAt x k + 1)

theorem short (hN : 2 ≤ N) (k : Fin m) (x : D.Labels) :
    (D.near k x).length ≤ N^5 := by
  unfold near
  apply Nat.le_trans (List.length_filter_le _ _)
  rw [List.length_map]
  exact D.alphabet hN k

theorem mem_near (k : Fin m) (x y : D.Labels) :
    y ∈ D.near k x ↔ (∀ i, i ≠ k → y i = x i) ∧ D.gradeAt y k = D.gradeAt x k + 1 := by
  simp only [near,List.mem_filter,List.mem_map,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨v,_,rfl⟩,e⟩
    exact ⟨D.there k x v,e⟩
  · rintro ⟨other,e⟩
    refine ⟨⟨y k,D.covers k _,?_⟩,e⟩
    funext i
    by_cases h : i = k
    · subst i; exact D.here _ _ _
    · exact (D.there _ _ _ i h).trans (other i h).symm

theorem raises (k : Fin m) (x y : D.Labels) (h : y ∈ D.near k x) :
    D.score y = D.score x + 1 := by
  obtain ⟨other,hk⟩ := (D.mem_near k x y).mp h
  have count (l : List (Fin m)) :
      (l.map (D.gradeAt y)).sum = (l.map (D.gradeAt x)).sum + l.count k := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      simp only [List.map_cons,List.sum_cons,List.count_cons,beq_iff_eq,ih]
      by_cases e : i = k
      · subst i
        rw [ite_eq_left rfl,hk]
        omega
      · have he : D.gradeAt y i = D.gradeAt x i := by rw [gradeAt,gradeAt,other i e]
        rw [ite_eq_right e,he]
        omega
  have e := count (List.finRange m)
  rw [(List.nodup_finRange m).count,ite_eq_left (List.mem_finRange k)] at e
  exact e

instance labelEq : DecidableEq D.Labels :=
  fun x y => if e : ∀ i, x i = y i then isTrue (funext e)
    else isFalse (fun h => e (fun i => congrFun h i))

private def productSchedule : {k : Nat} → {V : Fin k → Type} →
    (∀ i, Schedule (V i)) → Schedule (∀ i, V i)
  | 0, V, _ => ⟨[fun i => Fin.elim0 i],fun x => List.mem_singleton.mpr
      (funext fun i => Fin.elim0 i)⟩
  | k+1, V, sched =>
    let tail := productSchedule (k := k) (V := fun i => V i.succ) (fun i => sched i.succ)
    let pair := (sched 0).pair tail
    let join := fun (z : V 0 × (∀ i : Fin k, V i.succ)) => Fin.cases (motive := V) z.1 z.2
    ⟨pair.entries.map join,by
      intro x
      refine List.mem_map.mpr ⟨(x 0,fun i => x i.succ),pair.covers _,?_⟩
      funext i
      cases i using Fin.cases <;> simp [join]⟩

def schedule : Schedule D.Labels :=
  productSchedule (V := D.Value) fun k => ⟨D.values k,D.covers k⟩

end Digits
end ThinMatmul.ReaderResidue
