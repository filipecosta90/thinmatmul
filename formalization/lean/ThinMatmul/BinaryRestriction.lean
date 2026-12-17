import ThinMatmul.BinaryGroups

/-!
# One binary batch as three separate linear maps

The held map is unchanged. Each reader uses the split coefficients
on its own local coordinates and the original agreement transform.
-/
namespace ThinMatmul.BinaryBatch
open Lean.Grind ThinMatmul.Panel ThinMatmul.Interpolate ThinMatmul.DisjointRecovery
open ThinMatmul.PackedDigit ThinMatmul.MultiTensor ThinMatmul.BatchRestriction
universe u
variable {K : Type u} [Field K] {p a b c r n d s m I V : Nat} {w : Labels s}

abbrev Reader (s p I V d m n : Nat) :=
  OutputCopy I d m n × Dot V p s d n × (Fin s → Nat)

def readers (I V p d m n : Nat) (w : Labels s) (f : Fin 4 → Nat) :=
  cross (outputs I d m n) (cross (layout V p d n w) (axes s (f ∘ w)))

def result (K : Type u) [Field K] (p a b c I V d m n : Nat) (w : Labels s) : Tensor K where
  X := ChildX s a I d m n
  Y := Reader s p I V d m n
  Z := Reader s p I V d m n
  xs := childX s a I d m n
  ys := readers I V p d m n w (sourceLength a b c)
  zs := readers I V p d m n w (targetLength a b c)
  coeff x y z :=
    if x.1 = y.1 ∧ y.1 = z.1 ∧ y.2.1 = z.2.1 then convolutionBlocks w x.2 y.2.2 z.2.2
    else 0

variable (A : Laws K p a b c r) (S : Selection w d m)
theorem scaled (hw : Binary w) (t : Digits s (a+1)) (X Y : Fin s → Local (p+2))
    (hx : Shape w (sourceLength a b c) X) (hy : Shape w (targetLength a b c) Y) (x h k : Digits d m) (L M N : K) :
    total (indices (Schedule.fin (a+1)) s) (fun i =>
      total (indices (cells p (b+r)) s) (fun j =>
        total (indices (cells p (b+r+a)) s) (fun l =>
          base i j l * ((if leftWord S x t = i then L else 0) *
            (M * input A S h X j) * (N * output A S k Y l))))) =
      L*M*N * parent A S t X Y x h k := by
  rw [← word_slice A S hw t X Y hx hy x h k]
  let ys := indices (cells p (b+r)) s
  let zs := indices (cells p (b+r+a)) s
  let f := fun i => L*M*N * total ys (fun j => total zs (fun l =>
    base i j l * (input A S h X j * output A S k Y l)))
  refine Eq.trans ?_ (select _ (indices_nodup (Schedule.fin (a+1)) (List.nodup_finRange _) s)
    (leftWord S x t) (indices_cover ..) f)
  apply total_congr
  intro i _
  by_cases e : leftWord S x t = i
  · simp only [e,ite_true]
    unfold f
    rw [← pull]
    apply total_congr
    intro j _
    rw [← pull]
    apply total_congr
    intro l _
    grind
  · simp [e,Semiring.zero_mul,Semiring.mul_zero,total_zero]

def firstMap (q : Fin (m+n-1) → K)
    (y : Reader s p I V d m n) (j : RawY s p (b+r) I V d m n) :=
  (if y.1.1 = j.1.1 ∧ y.2.1.1 = j.2.1 then first q j.1.2 y.1.2 y.2.1.2.1 else 0) *
  input A S y.1.2 (attach y.2.1.2.2 y.2.2) j.2.2

def secondMap (q : Fin (m+n-1) → K)
    (z : Reader s p I V d m n) (k : RawY s p (b+r+a) I V d m n) :=
  (if z.1.1 = k.1.1 ∧ z.2.1.1 = k.2.1 then second q k.1.2 z.1.2 z.2.1.2.1 else 0) *
  output A S z.1.2 (attach z.2.1.2.2 z.2.2) k.2.2

def maps (I V : Nat) (q : Fin (m+n-1) → K) :
    Maps (original K s p a b r I V d m n) (result K p a b c I V d m n w) :=
  ⟨heldMap S q,firstMap A S q,secondMap A S q⟩

theorem form_eq (hw : Binary w) (q : Fin (m+n-1) → K)
    (x : ChildX s a I d m n) (y z : Reader s p I V d m n)
    (hx : Shape w (sourceLength a b c) (attach y.2.1.2.2 y.2.2))
    (hy : Shape w (targetLength a b c) (attach z.2.1.2.2 z.2.2)) :
    (original K s p a b r I V d m n).form (heldMap S q x)
      (firstMap A S q y) (secondMap A S q z) =
    run A S q x.2 y.2.2 z.2.2 x.1 y.1 z.1 y.2.1 z.2.1 := by
  refine Eq.trans (both (groups I d m n) (List.finRange (dotCount V p s))
    (indices (Schedule.fin (a+1)) s) (indices (cells p (b+r)) s)
    (indices (cells p (b+r+a)) s) (groups_nd ..) (List.nodup_finRange _) base
    (heldMap S q x) (firstMap A S q y) (secondMap A S q z)) ?_
  rw [BatchRestriction.groups,total_cross]
  apply total_congr
  intro g _
  rw [exchange]
  apply total_congr
  intro i _
  apply total_congr
  intro e _
  exact scaled A S hw x.2 (attach y.2.1.2.2 y.2.2) (attach z.2.1.2.2 z.2.2)
    hx hy x.1.2 y.1.2 z.1.2 (if x.1.1 = g then held q e x.1.2 else 0)
    (if y.1.1 = g ∧ y.2.1.1 = i then first q e y.1.2 y.2.1.2.1 else 0)
    (if z.1.1 = g ∧ z.2.1.1 = i then second q e z.1.2 z.2.1.2.1 else 0)

theorem valid (I V : Nat) (hw : Binary w)
    (q : Fin (m+n-1) → K) (distinct : Function.Injective q) :
    (maps A S I V q).Valid := by
  intro x _ y hy z hz
  change ChildX s a I d m n at x
  change Reader s p I V d m n at y z
  have ey := mem_cross.mp (mem_cross.mp (show y ∈ readers I V p d m n w
    (sourceLength a b c) from hy)).2
  have ez := mem_cross.mp (mem_cross.mp (show z ∈ readers I V p d m n w
    (targetLength a b c) from hz)).2
  have fy := (axes_mem _ _).mp ey.2
  have fz := (axes_mem _ _).mp ez.2
  have dot := (mem_cross.mp (mem_cross.mp ey.1).2).2
  have out := (mem_cross.mp (mem_cross.mp ez.1).2).2
  have pos : 0 < p+2 := Nat.succ_pos _
  exact (form_eq A S hw q x y z (attach_shape pos _ _ _ dot _ fy)
    (attach_shape pos _ _ _ out _ fz)).trans
    (run_correct A S q hw distinct _ _ _ fy fz _ _ _ _ _ ey.1 ez.1)

end ThinMatmul.BinaryBatch
