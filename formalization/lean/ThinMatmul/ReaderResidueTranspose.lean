import ThinMatmul.ReaderResidueAlignment

/-!
# Inverse transpose on a scheduled part

Taking transpose by summing its actual matrix entries works over a
commutative ring. The two reader changes preserve the coefficient
pairing exactly, including on non-field coefficient algebras.
-/

namespace ThinMatmul.ReaderResidue
open Lean.Grind ThinMatmul.Panel
open ThinMatmul.SpareCopies (Op Linear Vec plus scale)
open ThinMatmul.Layer (delta)
universe u
variable {K : Type u} [CommRing K] {I : Type} [DecidableEq I]
  {d h n N : Nat}

def pairing (l : Schedule I) (x y : Vec K I) :=
  total (uniq l.entries) fun i => x i * y i

def transpose (l : Schedule I) (A : Op K I) : Op K I :=
  fun x i => pairing l x (A (delta i))

theorem pairing_delta (l : Schedule I) (x : Vec K I) (i : I) :
    pairing l x (delta i) = x i := by
  refine Eq.trans ?_ ((total_delta _ (uniq_nodup l.entries) i (x i)).trans
    (ite_eq_left ((mem_uniq _ _).mpr (l.covers i))))
  apply total_congr
  intro j _
  unfold delta
  split <;> grind

theorem transpose_linear (l : Schedule I) (A : Op K I) : Linear (transpose l A) := by
  constructor
  · intro x y
    funext i
    simp only [transpose,pairing,plus,Semiring.right_distrib,total_add]
  · intro a x
    funext i
    simp only [transpose,pairing,scale,Semiring.mul_assoc]
    exact (through_total _ _ (fun b => a*b) (Semiring.left_distrib a)).symm

theorem transpose_pairing (l : Schedule I) (A : Op K I) (lin : Linear A) (x y : Vec K I) :
    pairing l (transpose l A x) y = pairing l x (A y) := by
  let f := fun i j => (x j * A (delta i) j)*y i
  refine Eq.trans ?_ ((exchange (uniq l.entries) (uniq l.entries) f).trans ?_)
  · apply total_congr
    intro i _
    exact through_total _ _ (fun a => a*y i) (fun _ _ => Semiring.right_distrib ..)
  · apply total_congr
    intro j _
    have full : Window.Local A j l.entries := by
      intro u v e
      rw [show u = v from funext (fun i => e i (l.covers i))]
    have h := Window.row_sum A lin j l.entries full y
    unfold f
    simp only [Semiring.mul_assoc]
    refine Eq.trans (through_total _ _ (fun a => x j * a) (Semiring.left_distrib _)).symm ?_
    rw [h]

theorem transpose_cancel (l : Schedule I) (A B : Op K I) (lin : Linear B)
    (inv : ∀ x, B (A x) = x) (x : Vec K I) : transpose l A (transpose l B x) = x := by
  funext i
  change pairing l (transpose l B x) (A (delta i)) = _
  rw [transpose_pairing l B lin,inv,pairing_delta]

def inverseTranspose (l : Schedule I) (A : SpareCopies.Iso K I) : SpareCopies.Iso K I where
  f := transpose l A.g
  g := transpose l A.f
  lf := transpose_linear _ _
  lg := transpose_linear _ _
  fg := transpose_cancel l _ _ A.lf A.fg
  gf := transpose_cancel l _ _ A.lg A.gf

theorem inverseTranspose_pair (l : Schedule I) (A : SpareCopies.Iso K I)
    (x y : Vec K I) :
    pairing l ((inverseTranspose l A).f x) (A.f y) = pairing l x y := by
  change pairing l (transpose l A.g x) _ = _
  rw [transpose_pairing l _ A.lg,A.gf]

/-- First move uses the input basis. Second move uses its inverse
    transpose. The two endomorphisms have the same physical slots. -/
def readerMatrix (K : Type u) [CommRing K] (s branch : Bool) (hn : 0 < n)
    (hh : 0 < h) (p : Shape N) (div : p.d ∣ h) (len : p.L = (n+1)*h)
    (dv : ReaderSwap.width s branch n ∣ p.v) : SpareCopies.Iso K p.Point :=
  let A := onShape K s branch hn hh p div len dv
  if s then inverseTranspose p.schedule A else A

end ThinMatmul.ReaderResidue
