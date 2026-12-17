import ThinMatmul.LayerPacking
import ThinMatmul.BatchRestriction

/-!
# The whole held-leg map of one batch

The copy address consists of a whole-group number, a triple of
square-test tags, and the unchanged polynomial digits. Inverting the
chosen permutation while reading the inputs is sufficient to realize
the whole map with a single masked evaluation pass.
-/
namespace ThinMatmul.Layer.Held
open Lean.Grind ThinMatmul.Panel ThinMatmul.DisjointRecovery ThinMatmul.Interpolate
open ThinMatmul.BatchRestriction ThinMatmul.PackedDigit
universe u
variable {K : Type u} [Field K] {d m n s a I : Nat} {w : Labels s}
variable (S : Selection w d m)

def undo (x : Digits d m) (k : Fin s) : Fin s :=
  let l := (List.finRange s).map (S.order x)
  have mem : k ∈ l := (S.perm x).mem_iff.mpr (List.mem_finRange _)
  ⟨l.idxOf k, by simpa [l] using List.idxOf_lt_length_of_mem mem⟩

theorem undo_order (x : Digits d m) (k : Fin s) : undo S x (S.order x k) = k := by
  let l := (List.finRange s).map (S.order x)
  have nd : l.Nodup := (S.perm x).nodup_iff.mpr (List.nodup_finRange _)
  have h := nd.idxOf_getElem k.val (by simp [l])
  exact Fin.ext (by simpa [l,undo] using h)

theorem order_undo (x : Digits d m) (k : Fin s) : S.order x (undo S x k) = k := by
  obtain ⟨i,_,e⟩ := List.mem_map.mp ((S.perm x).mem_iff.mpr (List.mem_finRange k))
  rw [← e,undo_order]

theorem left_match (x : Digits d m) (i j : Digits s (a+1)) :
    leftWord S x j = i ↔ i ∘ undo S x = j := by
  constructor
  · rintro rfl
    funext k
    simp [leftWord,order_undo]
  · rintro rfl
    funext k
    simp [leftWord,undo_order]

variable (q : Fin (m+n-1) → K)

theorem held_sum (i : RawX s a I d m n) (v : ChildX s a I d m n → K) :
    total (childX s a I d m n) (fun x => heldMap S q x i * v x) =
    total (indices (Schedule.fin m) d) (fun x =>
      held q i.1.2 x * v ((i.1.1,x),i.2 ∘ undo S x)) := by
  rw [childX,total_cross,outputs,total_cross]
  let f := fun g : Fin (copyCount I d m n) =>
    total (indices (Schedule.fin m) d) (fun x =>
      held q i.1.2 x * v ((g,x),i.2 ∘ undo S x))
  refine Eq.trans ?_ (BatchRestriction.select _ (List.nodup_finRange _)
    i.1.1 (List.mem_finRange _) f)
  apply total_congr
  intro g _
  by_cases e : i.1.1 = g
  · rw [ite_eq_left e]
    unfold f
    apply total_congr
    intro x _
    refine Eq.trans ?_ (BatchRestriction.select _
      (indices_nodup (Schedule.fin (a+1)) (List.nodup_finRange _) _) (i.2 ∘ undo S x)
      (indices_cover _ _) (fun j => held q i.1.2 x * v ((g,x),j)))
    apply total_congr
    intro j _
    by_cases hj : i.2 ∘ undo S x = j
    · simp [heldMap,e,(left_match S x i.2 j).mpr hj,hj]
    · simp [heldMap,hj,mt (left_match S x i.2 j).mp hj,Semiring.zero_mul]
  · simp [heldMap,e,Ne.symm e,Semiring.zero_mul,total_zero]

def tags (d m n : Nat) := Square.schedule d (max m n)

def tag (i : Fin (T d m n)) : Triple := (tags d m n).get i

def key (d m n : Nat) (t : Triple) : Fin (T d m n) :=
  if h : t ∈ tags d m n then
    ⟨(tags d m n).idxOf t,List.idxOf_lt_length_of_mem h⟩
  else ⟨0,(T_bounds d m n).1⟩

theorem tag_key {t : Triple} (ht : t ∈ tags d m n) : tag (key d m n t) = t := by
  simp [tag,key,ht]
  exact List.getElem_idxOf _

variable (distinct : Function.Injective q) (hn : 0 < n) (hg : 0 < copyCount I d m n)

def pass (a : Nat) : Pass K (ChildX s a I d m n) (RawX s a I d m n) where
  T := Fin (copyCount I d m n) × Fin (Interpolate.T d m n) × Digits s (a+1)
  enumeration := (Schedule.fin _).pair ((Schedule.fin _).pair (Power.alphabet (a+1) s))
  base := (⟨0,hg⟩,⟨0,(T_bounds d m n).1⟩,fun _ => 0)
  p := m+n-1
  d := d
  m := m
  M := Power.evaluation q distinct
  place := fun _ => Power.castWord (by omega)
  inj := fun _ => Power.cast_injective _
  keep := fun z x => decide (heldTag x = (tag z.2.1).1)
  source := fun z x => ((z.1,x),z.2.2 ∘ undo S x)
  pick := fun i => ((i.1.1,key d m n i.1.2.1,i.2),i.1.2.2)

theorem run (i : RawX s a I d m n) (hi : i ∈ rawX s a I d m n)
    (v : ChildX s a I d m n → K) :
    (pass S q distinct hn hg a).eval v i =
      total (childX s a I d m n) (fun x => heldMap S q x i * v x) := by
  have ht : i.1.2.1 ∈ tags d m n :=
    (mem_cross.mp (mem_cross.mp (mem_cross.mp hi).1).2).1
  rw [held_sum]
  simp only [Pass.eval,pass,tag_key ht]
  apply total_congr
  intro x _
  by_cases e : heldTag x = i.1.2.1.1
  · simp only [held,e,decide_true,ite_true]
    rfl
  · simp [held,e,Semiring.mul_zero,Semiring.zero_mul]

theorem space (a : Nat) :
    (pass S q distinct hn hg a).enumeration.size * (m+n-1)^d ≤ I * (a+1)^s := by
  have len : (Power.alphabet (a+1) s).size = (a+1)^s := by
    change (indices (Schedule.fin (a+1)) s).length = _
    rw [indices_size,Schedule.size_fin]
  simp only [pass,Schedule.size_pair,Schedule.size_fin,len]
  have ok : copyCount I d m n * (T d m n * (m+n-1)^d) ≤ I :=
    Nat.div_mul_le_self ..
  rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm ((a+1)^s), ← Nat.mul_assoc _ _ ((a+1)^s),
    ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ ok

end ThinMatmul.Layer.Held
