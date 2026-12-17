import ThinMatmul.FiniteFormula

/-!
Appendix D of the finite formula companion, last step. Use H² independent products of size b × b × k
as the H² blocks of a single product of size Hb × Hb × k. All ordinary
first forms remain coordinate reads, including those of unused copies.
The numbers of terms and extra forms do not increase.
-/
namespace ThinMatmul.Copies
open Lean.Grind ThinMatmul.FiniteFormula ThinMatmul.ScanCircuit ThinMatmul.Transpose
open ThinMatmul.PacketRecovery (packet_swap)
universe u
variable {I J : Type} {K : Type u} [CommRing K]
  {d b k H e r : Nat}

def combine (i : Fin H) (j : Fin b) : Fin (H*b) :=
  ⟨i.val*b+j.val, by
    have h := Nat.mul_le_mul_right b i.isLt
    rw [Nat.succ_mul] at h
    omega⟩

def major (pos : 0 < b) (i : Fin (H*b)) : Fin H :=
  ⟨i.val / b, (Nat.div_lt_iff_lt_mul pos).mpr i.isLt⟩

def minor (pos : 0 < b) (i : Fin (H*b)) : Fin b :=
  ⟨i.val % b, Nat.mod_lt _ pos⟩

@[simp] theorem join_split (pos : 0 < b) (i : Fin (H*b)) :
    combine (major pos i) (minor pos i) = i := by
  apply Fin.ext
  simp [major, minor, combine,Nat.div_add_mod']

def select (fit : H*H ≤ d) (i j : Fin H) : Fin d :=
  ⟨(combine i j).val, Nat.lt_of_lt_of_le (combine i j).isLt fit⟩

def blockRow (h : 0 < H) (i : Fin d) : Fin H := ⟨(i.val / H) % H, Nat.mod_lt _ h⟩
def blockCol (h : 0 < H) (i : Fin d) : Fin H := ⟨i.val % H, Nat.mod_lt _ h⟩

@[simp] theorem read_row (h : 0 < H) (fit : H*H ≤ d) (i j : Fin H) :
    blockRow h (select fit i j) = i := by
  apply Fin.ext
  simp [blockRow,select,combine,Nat.mul_comm i.val H,Nat.mul_add_div h,Nat.div_eq_of_lt j.isLt,
    Nat.mod_eq_of_lt i.isLt]

@[simp] theorem read_col (h : 0 < H) (fit : H*H ≤ d) (i j : Fin H) :
    blockCol h (select fit i j) = j := by
  apply Fin.ext
  simp [blockCol,select,combine,j.isLt,Nat.mod_eq_of_lt]

theorem sum_blocks (f : Fin (H*b) → K) :
    sumOn (List.finRange H) (fun i => sumOn (List.finRange b) (fun j => f (combine i j))) =
      sumOn (List.finRange (H*b)) f := by
  let g := fun n => if h : n < H*b then f ⟨n,h⟩ else 0
  have eq (i : Fin H) (j : Fin b) : g (i.val*b+j.val) = f (combine i j) :=
    dite_eq_left (combine i j).isLt
  simp only [← eq]
  exact (Panel.total_fin H (fun i => Panel.total (List.finRange b) (fun j =>
    g (i*b+j.val)))).trans ((Panel.total_blocks H b g).trans
      (Panel.total_pad (Nat.le_refl _) f))

theorem mul_out (l : List I) (f : I → K) (a : K) :
    sumOn l f * a = sumOn l (fun i => f i * a) := by
  induction l <;> simp_all only [sumOn_nil,sumOn_cons] <;> grind

def relabel [DecidableEq J] (l : List I) (map : I → J) (c : I → K) (j : J) :=
  sumOn l (fun i => c i * basis (map i) j)

theorem relabel_eq [DecidableEq J] (s : Schedule J) (hs : s.entries.Nodup)
    (l : List I) (map : I → J) (c : I → K) (x : J → K) :
    pairing s.entries (relabel l map c) x = pairing l c (fun i => x (map i)) := by
  change sumOn s.entries (fun j => sumOn l _ * x j) = _
  simp only [mul_out, Semiring.mul_assoc]
  rw [packet_swap (fun j i => c i * (basis (map i) j * x j))]
  simp only [sumOn_mul]
  exact congrArg (sumOn l) (funext fun i => congrArg (c i * ·) (pairing_basis s hs (map i) x))

abbrev XIndex (d b : Nat) := Fin d × Grid b b
abbrev YIndex (d b k : Nat) := Fin d × Grid b k
abbrev Row (d b e : Nat) := XIndex d b ⊕ Fin e

def schedule (d b k : Nat) := (Schedule.fin d).pair (grid b k)

structure Formula (K : Type u) (d b k r e : Nat) where
  extra : Fin e → XIndex d b → K
  choose : Fin r → Row d b e
  right : Fin r → YIndex d b k → K
  output : YIndex d b k → Fin r → K

namespace Formula
variable (F : Formula K d b k r e)

def left (X : XIndex d b → K) : Row d b e → K
  | .inl i => X i
  | .inr a => pairing (schedule d b b).entries (F.extra a) X

def Correct :=
  ∀ (X : XIndex d b → K) (Y : YIndex d b k → K) (a : Fin d) (i : Fin b) (l : Fin k),
    sumOn (List.finRange r) (fun w => F.output (a,i,l) w *
      (F.left X (F.choose w) * pairing (schedule d b k).entries (F.right w) Y)) =
    sumOn (List.finRange b) (fun j => X (a,i,j) * Y (a,j,l))

variable (h : 0 < H) (pos : 0 < b) (fit : H*H ≤ d)
def readX (x : XIndex d b) : Grid (H*b) (H*b) :=
  (combine (blockRow h x.1) x.2.1, combine (blockCol h x.1) x.2.2)

def readY (y : YIndex d b k) : Grid (H*b) k :=
  (combine (blockCol h y.1) y.2.1, y.2.2)

def single : Raw K (H*b) k r e where
  extra a := relabel (schedule d b b).entries (readX h) (F.extra a)
  choose w := Sum.map (readX h) id (F.choose w)
  right w := relabel (schedule d b k).entries (readY h) (F.right w)
  output o w := sumOn (List.finRange H) (fun t =>
    F.output (select fit (major pos o.1) t, minor pos o.1, o.2) w)

theorem left_eq (X : Grid (H*b) (H*b) → K) (w : Fin r) :
    pairing (grid (H*b) (H*b)).entries
      ((F.single h pos fit).left ((F.single h pos fit).choose w)) X =
    F.left (X ∘ readX h) (F.choose w) := by
  simp only [single]
  cases F.choose w with
  | inl i => exact pairing_basis (grid _ _) grid_nd _ X
  | inr a => exact relabel_eq (grid _ _) grid_nd _ _ _ X


theorem right_eq (Y : Grid (H*b) k → K) (w : Fin r) :
    pairing (grid (H*b) k).entries ((F.single h pos fit).right w) Y =
      pairing (schedule d b k).entries (F.right w) (Y ∘ readY h) :=
  relabel_eq (grid _ _) grid_nd _ _ _ _

theorem single_correct (ok : F.Correct) : (F.single h pos fit).Correct := by
  intro X Y o
  let L := F.left (X ∘ readX h)
  let R := fun w => pairing (schedule d b k).entries (F.right w) (Y ∘ readY h)
  let A := fun t => (select fit (major pos o.1) t, minor pos o.1, o.2)
  let term := fun w t => F.output (A t) w * (L (F.choose w) * R w)
  have step (w : Fin r) :
      (F.single h pos fit).output o w *
        (ScanCircuit.dot (grid (H*b) (H*b)).entries (F.single h pos fit).left
           ((F.single h pos fit).choose w) X *
         ScanCircuit.dot (grid (H*b) k).entries (F.single h pos fit).right w Y) =
      sumOn (List.finRange H) (term w) := by
    change sumOn (List.finRange H) (fun t => F.output (A t) w) *
      (pairing _ _ X * pairing _ _ Y) = _
    rw [left_eq, right_eq, mul_out]
  simp only [step]
  rw [packet_swap term, ← sum_blocks]
  apply congrArg (sumOn _)
  funext t
  refine (ok (X ∘ readX h) (Y ∘ readY h) (A t).1 (A t).2.1 (A t).2.2).trans ?_
  simp only [A, Function.comp_def, readX, readY, read_row, read_col, join_split]

/-- Integer form of the dimension ratio with H = floor(sqrt d). -/
theorem loss (h : 0 < H) (top : d < (H+1)*(H+1)) (b : Nat) :
    d*(b*b) ≤ 4*(H*b)*(H*b) := by
  have hl : H+1 ≤ 2*H := by omega
  have hh := Nat.mul_le_mul_right (b*b) (Nat.le_trans (Nat.le_of_lt top) (Nat.mul_le_mul hl hl))
  grind

include h pos fit in
theorem exists_formula {B a : Nat} (ok : F.Correct) (side : 2 ≤ H*b) (cap : H*b ≤ B)
    (narrow : k ≤ H*b) (wide : (H*b)^(a-2) ≤ k^(2*a))
    (terms : r^a ≤ (H*b*(H*b))^a*(H*b)) (gap : 16^a*e ≤ H*b*(H*b)) :
    ExistsFormula K B a := by
  exact ⟨H*b,k,r,e,F.single h pos fit,side,cap,narrow,wide,terms,gap,
    F.single_correct h pos fit ok⟩

end Formula
end ThinMatmul.Copies
