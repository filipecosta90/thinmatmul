import ThinMatmul.BatchRestrictionFactor
import ThinMatmul.InterpolateSize
import ThinMatmul.MultiTensor

/-!
# Source and target tensors of a single batch

The source retains only whole copy groups and whole groups of
reader dots. All its factors are ordinary convolutions. In the
target the coordinates of each child are in the order of the
prototype w, regardless of the copy number.
-/

namespace ThinMatmul.BatchRestriction
open Lean.Grind ThinMatmul.Interpolate ThinMatmul.Panel ThinMatmul.DisjointRecovery
open ThinMatmul.PackedDigit ThinMatmul.MultiTensor
universe u
variable {K : Type u} [Field K] {p a b c r n d s m I V : Nat}

def axes : (s : Nat) → (Fin s → Nat) → List (Fin s → Nat)
  | 0, _ => [Fin.elim0]
  | s+1, f =>
    (List.range (f 0)).flatMap fun x =>
      (axes s (fun j => f j.succ)).map fun v => Fin.cases x v

theorem axes_mem (f x : Fin s → Nat) : x ∈ axes s f ↔ ∀ i, x i < f i := by
  induction s with
  | zero =>
    have e : x = Fin.elim0 := funext fun i => Fin.elim0 i
    simp [axes,e]
  | succ s ih =>
    rw [axes,List.mem_flatMap,Fin.forall_fin_succ]
    constructor
    · rintro ⟨a,ha,h⟩
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
      exact ⟨List.mem_range.mp ha,(ih _ y).mp hy⟩
    · rintro ⟨h,k⟩
      refine ⟨_,List.mem_range.mpr h,List.mem_map.mpr ⟨_,(ih _ _).mpr k,?_⟩⟩
      funext i
      cases i using Fin.cases <;> rfl

theorem axes_nodup (f : Fin s → Nat) : (axes s f).Nodup := by
  induction s with
  | zero => simp [axes]
  | succ s ih =>
    rw [axes,List.Nodup,List.pairwise_flatMap]
    refine ⟨?_,?_⟩
    · intro i _
      apply List.Pairwise.map _ _ (ih _)
      intro u v ne e
      exact ne (funext fun j => congrFun e j.succ)
    · apply List.Pairwise.imp _ List.nodup_range
      intro i j ne u hu v hv e
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hu
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hv
      exact ne (congrFun e 0)

theorem axes_length (f : Fin s → Nat) : (axes s f).length = (List.ofFn f).prod := by
  induction s with
  | zero => simp [axes]
  | succ s ih =>
    rw [axes,List.length_flatMap,List.ofFn_succ]
    simp [ih,List.map_const',List.sum_replicate_nat]

abbrev Group (I d m n : Nat) := Fin (copyCount I d m n) × Address d m n

def groups (I d m n : Nat) :=
  cross (List.finRange (copyCount I d m n)) (evaluations d m n)

theorem evaluations_nd (d m n : Nat) : (evaluations d m n).Nodup :=
  cross_nodup (copies_nodup ..) (indices_nodup _ (List.nodup_finRange _) _)

theorem groups_nd (I d m n : Nat) : (groups I d m n).Nodup :=
  cross_nodup (List.nodup_finRange _) (evaluations_nd ..)

abbrev RawX (s a I d m n : Nat) := Group I d m n × Digits s (a+1)
abbrev RawY (s p b I V d m n : Nat) :=
  Group I d m n × Fin (dotCount V p s) × Word s (Cell p b)

def rawX (s a I d m n : Nat) :=
  cross (groups I d m n) (indices (Schedule.fin (a+1)) s)

def rawY (s p b I V d m n : Nat) :=
  cross (groups I d m n) (cross (List.finRange (dotCount V p s)) (indices (cells p b) s))

def base {K : Type u} [CommRing K] (t : Digits s (a+1)) (X : Word s (Cell p b)) (Y : Word s (Cell p (b+a))) : K :=
  prod (fun i => coefficient (t i) (X i) (Y i))

def original (K : Type u) [Field K] (s p a b r I V d m n : Nat) : Tensor K where
  X := RawX s a I d m n
  Y := RawY s p (b+r) I V d m n
  Z := RawY s p (b+r+a) I V d m n
  xs := rawX s a I d m n
  ys := rawY s p (b+r) I V d m n
  zs := rawY s p (b+r+a) I V d m n
  coeff x y z :=
    if x.1 = y.1 ∧ x.1 = z.1 ∧ y.2.1 = z.2.1 then base x.2 y.2.2 z.2.2 else 0

abbrev ChildX (s a I d m n : Nat) := OutputCopy I d m n × Digits s (a+1)
abbrev ChildY (s p I V d m n : Nat) :=
  OutputCopy I d m n × OutputDot V p s d n × (Fin s → Nat)

def childX (s a I d m n : Nat) :=
  cross (outputs I d m n) (indices (Schedule.fin (a+1)) s)

def childY (I V d m n : Nat) (hp : 0 < p) (w : Labels s) (f : Fin 4 → Nat) :=
  cross (outputs I d m n) (cross (returned V d n hp w) (axes s (f ∘ w)))

def result (K : Type u) [Field K] (a b c I V d m n : Nat) (hp : 0 < p)
    (w : Labels s) : Tensor K where
  X := ChildX s a I d m n
  Y := ChildY s p I V d m n
  Z := ChildY s p I V d m n
  xs := childX s a I d m n
  ys := childY I V d m n hp w (sourceLength a b c)
  zs := childY I V d m n hp w (targetLength a b c)
  coeff x y z :=
    if x.1 = y.1 ∧ y.1 = z.1 ∧ y.2.1 = z.2.1 then convolutionBlocks w x.2 y.2.2 z.2.2
    else 0

end ThinMatmul.BatchRestriction
