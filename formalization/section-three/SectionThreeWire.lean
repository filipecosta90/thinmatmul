import SectionThreeVector
import ThinMatmul.SparseLayerRun

/-! A register network for the coefficient sweep. Both input and output
digit alphabets fit in R positions. The unoccupied positions do not
affect any requested output. -/
set_option autoImplicit false
namespace ThinMatmul.SectionThree.Wire
open Polynomial SharedScan Layer
variable {K : Type} [Field K] {d m n R H t : ℕ}

abbrev Slot (d R t : ℕ) := Word d R × Fin (t+1)

def mix (hm : m ≤ R) (hn : n ≤ R) (S : Finset (Fin d)) (r : Word d n) (c : Word d m) :
    Word d R := fun i => if i ∈ S then Fin.castLE hn (r i) else Fin.castLE hm (c i)

theorem update (hm : m ≤ R) (hn : n ≤ R) (S : Finset (Fin d)) (r : Word d n) (c : Word d m)
    {i : Fin d} (hi : i ∉ S) (j : Fin m) :
    Function.update (mix hm hn (insert i S) r c) i (Fin.castLE hm j) =
      mix hm hn S r (Function.update c i j) := by
  funext k
  by_cases h : k = i
  · subst k; simp [mix,hi]
  · simp [mix,h]

noncomputable def edge (A : Fin n → Fin m → K[X]) (hm : m ≤ R) (i : Fin d)
    (p : Slot d R t) (e : Fin m × Fin (H+1)) : Slot d R t × K :=
  ((Function.update p.1 i (Fin.castLE hm e.1),⟨p.2.val-e.2.val,by omega⟩),
    if a : (p.1 i).val < n then
      if e.2.val ≤ p.2.val then (A ⟨_,a⟩ e.1).coeff e.2.val else 0
    else 0)

noncomputable def digit (A : Fin n → Fin m → K[X]) (hm : m ≤ R) (H t : ℕ) (i : Fin d) :
    Step K (Slot d R t) (m*(H+1)) := fun p =>
  ⟨(p,0),Finset.univ.toList.map (edge (H:=H) A hm i p),by simp⟩

theorem step (A : Fin n → Fin m → K[X]) (deg : ∀ i j, (A i j).natDegree ≤ H)
    (hm : m ≤ R) (hn : n ≤ R) (S : Finset (Fin d)) (x : Word d m → K[X])
    (v : Slot d R t → K) (r : Word d n)
    (prev : ∀ c k, v (mix hm hn S r c,k) =
      (partialRow (fun _ => A) r x S c).coeff k.val)
    {i : Fin d} (hi : i ∉ S) (c : Word d m) (k : Fin (t+1)) :
    applyStep (digit A hm H t i) v (mix hm hn (insert i S) r c,k) =
      (partialRow (fun _ => A) r x (insert i S) c).coeff k.val := by
  rw [vector_step _ deg _ _ _ _ hi]
  simp only [applyStep,digit,Row.eval,Row.read,zero_mul,zero_add,GradedExpansion.Plan.sumOn,
    List.map_map,← List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset,
    Fintype.sum_prod_type,Function.comp_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun l _ => ?_
  have good : (mix hm hn (insert i S) r c i).val < n := by simp [mix]
  simp only [edge,update hm hn S r c hi,dite_eq_left good,prev]
  by_cases le : l.val ≤ k.val
  · simp [le,mix]
  · simp [le]

/-- The banks encode the output digits already processed and the input
digits still waiting. No initialized value is needed outside the image
of the original input. -/
theorem layers (A : Fin n → Fin m → K[X]) (deg : ∀ i j, (A i j).natDegree ≤ H)
    (hm : m ≤ R) (hn : n ≤ R) (S : Finset (Fin d)) (t : ℕ) :
    ∃ fs : List (Step K (Slot d R t) (m*(H+1))), fs.length = S.card ∧
      ∀ (x : Word d m → K[X]) (v : Slot d R t → K),
        (∀ c k, v (Fin.castLE hm ∘ c,k) = (x c).coeff k.val) →
        ∀ r c k, run fs v (mix hm hn S r c,k) =
          (partialRow (fun _ => A) r x S c).coeff k.val := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨[],by simp,fun x v init r c k => ?_⟩
    have e : mix hm hn ∅ r c = Fin.castLE hm ∘ c := by funext j; simp [mix]
    rw [e,partial_empty]
    exact init _ _
  | @insert i S hi ih =>
    obtain ⟨fs,len,prev⟩ := ih
    refine ⟨fs ++ [digit A hm H t i],by simp [Finset.card_insert_of_notMem hi,len],
      fun x v init r c k => ?_⟩
    rw [run_append]
    exact step A deg hm hn S x _ r (prev x v init r) hi c k

/-- Truncated polynomial tensor application as a linear register network.
This includes the scatter and both alternating banks. -/
theorem compile (A : Fin n → Fin m → K[X]) (deg : ∀ i j, (A i j).natDegree ≤ H)
    (hm : m ≤ R) (hn : n ≤ R) (pos : 0 < m) (d t : ℕ) :
    ∃ N : Transpose.Network K (Slot d R t) (Slot d R t),
      N.cost ≤ R^d * (t+1) * (1 + 3*(m*(H+1)+1)*d) ∧
      ∀ (x : Word d m → K[X]) (v : Slot d R t → K),
        (∀ c k, v (Fin.castLE hm ∘ c,k) = (x c).coeff k.val) →
        ∀ r k, N.eval v (Fin.castLE hn ∘ r,k) =
          (evaluate (fun _ : Fin d => A) r x).coeff k.val := by
  obtain ⟨fs,len,ok⟩ := layers A deg hm hn (Finset.univ : Finset (Fin d)) t
  let s : Schedule (Slot d R t) := ⟨Finset.univ.toList,fun a => by simp⟩
  have nd : s.entries.Nodup := Finset.nodup_toList _
  refine ⟨Sparse.network s nd fs,?_,?_⟩
  · have size : s.size = R^d*(t+1) := by simp [s,Schedule.size,Slot,Word]
    simpa only [size,len,Finset.card_fin,Sparse.work] using Sparse.cost s nd fs
  · intro x v init r k
    let c : Word d m := fun _ => ⟨0,pos⟩
    have e : mix hm hn Finset.univ r c = Fin.castLE hn ∘ r := by funext j; simp [mix]
    rw [Sparse.correct,← e,ok x v init,partial_full]

end ThinMatmul.SectionThree.Wire
