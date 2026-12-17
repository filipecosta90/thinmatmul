import ThinMatmul.LayerScatter

/-!
# Recovering the reader word from the split columns

A split column recovers its branch and all live coordinates on that
branch. The branch word determines the proposed held word, which
in turn determines the permutation of all remaining coordinates.
-/
namespace ThinMatmul.Layer.Reader
open Lean.Grind ThinMatmul.Panel ThinMatmul.Interpolate ThinMatmul.PackedDigit
open ThinMatmul.BatchRestriction ThinMatmul.DisjointRecovery
universe u
variable {K : Type u} [Field K] {s d m n p L : Nat} {w : Labels s}

abbrev Child (s d m p : Nat) := Digits d m × Digits s p × (Fin s → Nat)

def childrenList (hp : 0 < p) (w : Labels s) (bound : Fin 4 → Nat) (d m : Nat) :=
  PackedDigit.cross (indices (Schedule.fin m) d)
    (PackedDigit.cross (dots hp s w) (axes s (bound ∘ w)))

structure Splitter (K : Type u) [Field K] (p L : Nat) where
  b : Nat
  c : Nat
  r : Nat
  size : (p+1)*r = b+c
  pos : 0 < b+r
  bound : Fin 4 → Nat
  bound_eq : ∀ l, bound l = if l = 3 then c else b
  M : Power.Square K (Split.degree p b r)
  row : Cell p L → Fin (Split.degree p b r)
  value : Fin 4 → Local p → Cell p L → K
  entry : ∀ l x (hx : x.2 < bound l) i,
    M.mat (row i) ((Split.number size).idx
      (Split.loc l x (by rw [← bound_eq]; exact hx))) = value l x i

namespace Splitter
variable (A : Splitter K p L) (hp : 0 < p) (S : Selection w d m)

abbrev width := Split.degree p A.b A.r

theorem width_pos : 0 < A.width := Nat.mul_pos (Nat.succ_pos _) A.pos

abbrev Coord := Digits s A.width

def ok (x : Child s d m p) := x ∈ childrenList hp w A.bound d m

def atPos (x : Child s d m p) (i : Fin s) := attach x.2.1 x.2.2 (S.order x.1 i)

theorem at_shape (x : Child s d m p) (hx : A.ok hp (w := w) x) (i : Fin s) :
    (atPos S x i).2 < (if S.code x.1 i = 3 then A.c else A.b) ∧
      (S.code x.1 i ≠ 0 → (atPos S x i).1.val = 0) := by
  obtain ⟨h,g⟩ := mem_cross.mp (mem_cross.mp hx).2
  rw [← A.bound_eq,S.labels]
  exact attach_shape hp w A.bound _ h _ ((axes_mem _ _).mp g) _

def address (x : Child s d m p) : Digits s A.width :=
  if h : x ∈ childrenList hp w A.bound d m then
    fun i => (Split.number A.size).idx
      (Split.loc (S.code x.1 i) (atPos S x i) (A.at_shape hp S x h i).1)
  else fun _ => ⟨0,A.width_pos⟩

theorem decode (x : Child s d m p) (hx : A.ok hp (w := w) x) (i : Fin s) :
    let z := (Split.number A.size).elt (A.address hp S x i)
    (Split.branch z,Split.localIndex hp z) = (S.code x.1 i,atPos S x i) := by
  unfold ok at hx
  rw [address,dite_eq_left hx]
  simp only [Numbering.read,Split.branch_loc]
  exact Prod.ext rfl (Split.local_loc hp _ _ _ (A.at_shape hp S x hx i).2)

theorem injection (x : Child s d m p) (hx : A.ok hp (w := w) x)
    (y : Child s d m p) (hy : A.ok hp (w := w) y)
    (e : A.address hp S x = A.address hp S y) : x = y := by
  have eq (i) : (S.code x.1 i,atPos S x i) = (S.code y.1 i,atPos S y i) := by
    rw [← A.decode hp S x hx i,← A.decode hp S y hy i,e]
  have id : x.1 = y.1 := S.inj (funext fun i => congrArg Prod.fst (eq i))
  have rest (j) : attach x.2.1 x.2.2 j = attach y.2.1 y.2.2 j := by
    have z := congrArg Prod.snd (eq (Held.undo S y.1 j))
    simpa only [atPos,id,Held.order_undo] using z
  exact Prod.ext id (Prod.ext (funext fun i => congrArg Prod.fst (rest i))
    (funext fun i => congrArg Prod.snd (rest i)))

def scatter : Scatter (Child s d m p) (Digits s A.width) :=
  ⟨childrenList hp w A.bound d m,
   cross_nodup (indices_nodup _ (List.nodup_finRange _) _)
    (cross_nodup (dots_nodup hp w) (axes_nodup _)), A.address hp S,A.injection hp S⟩

theorem coeff (x : Child s d m p) (hx : x ∈ (A.scatter hp S).keys)
    (v : Word s (Cell p L)) :
    prod (fun i => A.M.mat (A.row (v i)) ((A.scatter hp S).col x i)) =
    prod (fun i => A.value (S.code x.1 i) (atPos S x i) (v i)) := by
  change x ∈ childrenList hp w A.bound d m at hx
  simp only [scatter]
  rw [address,dite_eq_left hx]
  apply congrArg prod
  funext i
  exact A.entry _ _ (by rw [A.bound_eq]; exact (A.at_shape hp S x hx i).1) _

end Splitter
end ThinMatmul.Layer.Reader
