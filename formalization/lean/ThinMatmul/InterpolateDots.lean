import ThinMatmul.InterpolateChildren

/-!
# The reader dot left by the split

Only label zero contributes a nontrivial dot. For the other labels
we fix the otherwise unused address to zero. The resulting schedule
has no repetitions and contains p^(number of zero labels) entries.
-/

namespace ThinMatmul.Interpolate
open Lean.Grind ThinMatmul.Panel ThinMatmul.PackedDigit
universe u
variable {K : Type u} [CommRing K] {a b c d s m n p : Nat} (hp : 0 < p)

def positions (hp : 0 < p) (l : Fin 4) :=
  if l = 0 then List.finRange p else [⟨0,hp⟩]

def dots (hp : 0 < p) : (s : Nat) → Labels s → List (Digits s p)
  | 0, _ => [Fin.elim0]
  | s+1, w =>
    (positions hp (w 0)).flatMap fun i =>
      (dots hp s (fun j => w j.succ)).map fun u => Fin.cases i u

theorem dots_length (w : Labels s) :
    (dots hp s w).length = p ^ ((List.ofFn w).count 0) := by
  induction s with
  | zero => simp [dots]
  | succ s ih =>
    rw [dots,List.length_flatMap,List.ofFn_succ,List.count_cons]
    simp only [List.length_map,ih,List.map_const',List.sum_replicate_nat]
    by_cases h : w 0 = 0 <;> simp [positions,h,Nat.pow_succ,Nat.mul_comm]

theorem dots_nodup (w : Labels s) : (dots hp s w).Nodup := by
  induction s with
  | zero => simp [dots]
  | succ s ih =>
    have nd : (positions hp (w 0)).Nodup := by
      unfold positions
      split
      · exact List.nodup_finRange _
      · simp
    rw [dots,List.Nodup,List.pairwise_flatMap]
    refine ⟨?_,?_⟩
    · intro i _
      apply List.Pairwise.map _ _ (ih _)
      intro u v ne e
      apply ne
      funext j
      exact congrFun e j.succ
    · apply List.Pairwise.imp _ nd
      intro i j ne u hu v hv e
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hu
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hv
      exact ne (congrFun e 0)

theorem dots_canonical (w : Labels s) (u : Digits s p) (hu : u ∈ dots hp s w) :
    ∀ i, w i ≠ 0 → (u i).val = 0 := by
  induction s with
  | zero => exact fun i => Fin.elim0 i
  | succ s ih =>
    rw [dots] at hu
    obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp hu
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    rw [Fin.forall_fin_succ]
    refine ⟨?_,ih _ _ hv⟩
    intro e
    simp [positions,e] at hi
    simp [hi]

def attach (u : Digits s p) (X : Fin s → Nat) := fun i => (u i,X i)

theorem attach_shape (w : Labels s) (length : Fin 4 → Nat) (u : Digits s p)
    (hu : u ∈ dots hp s w) (X : Fin s → Nat) (valid : ∀ i, X i < length (w i)) :
    Shape w length (attach u X) :=
  fun i => ⟨valid i,dots_canonical hp w u hu i⟩

def convolutionBlocks (w : Labels s) (t : Fin s → Fin (a+1)) (X Y : Fin s → Nat) : K :=
  prod (fun i => if (if w i = 3 then X i = (t i).val + Y i else Y i = X i + (t i).val)
    then 1 else 0)

theorem return_dot (w : Labels s) (u v : Digits s p)
    (hu : u ∈ dots hp s w) (hv : v ∈ dots hp s w)
    (t : Fin s → Fin (a+1)) (X Y : Fin s → Nat) :
    children (K := K) w t (attach u X) (attach v Y) =
    if u = v then convolutionBlocks w t X Y else 0 := by
  let f := fun i => if u i = v i then (1 : K) else 0
  let g := fun i => if (if w i = 3 then X i = (t i).val + Y i else Y i = X i + (t i).val)
    then (1 : K) else 0
  refine Eq.trans (b := prod f * prod g) ?_ ?_
  · rw [prod_mul]
    apply congrArg prod
    funext i
    have eq : (w i = 0 → u i = v i) ↔ u i = v i := by
      constructor
      · intro h
        by_cases e : w i = 0
        · exact h e
        · exact Fin.ext ((dots_canonical hp _ u hu i e).trans (dots_canonical hp _ v hv i e).symm)
      · exact fun h _ => h
    simp only [child,attach,eq,f,g]
    split <;> split <;> split <;> grind
  · unfold f
    rw [prod_delta]
    split <;> simp_all [Semiring.one_mul,Semiring.zero_mul,convolutionBlocks,g]

end ThinMatmul.Interpolate
