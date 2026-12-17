import ThinMatmul.PackedRamTable

/-!
# Adjacent columns and cropping in row order

The last group of each row is padded separately. Cropping that row
before writing the next one removes precisely the unused lanes.
-/
namespace ThinMatmul.PackedRam
open Lean.Grind Universal
universe u v z
variable {U : Type u} {V : Type v} {W : Type z}
variable {g q M m P : Nat}

abbrev Cell (M P : Nat) := Fin M × Fin P

def concatenate (a : Fin q → Fin g → U) : List U :=
  (List.ofFn (fun j => List.ofFn (a j))).flatten

theorem concatenate_length (a : Fin q → Fin g → U) : (concatenate a).length = q*g := by
  induction q with
  | zero => simp [concatenate]
  | succ q ih =>
    rw [concatenate,List.ofFn_succ,List.flatten_cons,List.length_append,List.length_ofFn]
    change g + (concatenate (fun i : Fin q => a i.succ)).length = _
    rw [ih,Nat.succ_mul,Nat.add_comm]

theorem concatenate_entry (a : Fin q → Fin g → U) (i : Fin q) (k : Fin g)
    (h : i.val*g+k.val < (concatenate a).length) :
    (concatenate a)[i.val*g+k.val] = a i k := by
  induction q with
  | zero => exact Fin.elim0 i
  | succ q ih =>
    have e : concatenate a = List.ofFn (a 0) ++ concatenate (fun i : Fin q => a i.succ) := by
      rw [concatenate,List.ofFn_succ,List.flatten_cons]; rfl
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.val_zero,Nat.zero_mul,Nat.zero_add]
      rw [List.getElem_of_eq e,List.getElem_append_left (by simp),List.getElem_ofFn]
    | succ i =>
      simp only [Fin.val_succ,Nat.succ_mul] at h ⊢
      have len := List.length_ofFn (f:=a 0)
      rw [List.getElem_of_eq e,List.getElem_append_right (by omega)]
      simp only [show i.val*g+g+k.val-(List.ofFn (a 0)).length = i.val*g+k.val by omega]
      exact ih _ i _

/-- Flatten each row and discard the padding before concatenating rows. -/
def writeRows (P : Nat) (Y : Cell M q → Fin g → U) : List U :=
  (List.ofFn fun i => (concatenate fun j : Fin q => Y (i,j)).take P).flatten

def rowOrder (Z : Cell M P → U) : List U :=
  concatenate fun i j => Z (i,j)

theorem rowOrder_length (Z : Cell M P → U) : (rowOrder Z).length = M*P :=
  concatenate_length _

def left (g : Nat) (X : Cell M m → U) : Cell M m → Fin g → U := fun c _ => X c

def adjacent [Zero V] (g : Nat) (Y : Cell m P → V) (c : Cell m (blocks P g)) (a : Fin g) : V :=
  if h : c.2.val*g+a.val < P then Y (c.1,⟨_,h⟩) else 0

theorem index_split (j : Nat) (g : Nat) : j/g*g + j%g = j := by
  rw [Nat.mul_comm,Nat.div_add_mod]

def group (hg : 0 < g) (j : Fin P) : Fin (blocks P g) := ⟨j.val/g,block_lt j.isLt hg⟩
def lane (hg : 0 < g) (j : Fin P) : Fin g := ⟨j.val%g,Nat.mod_lt _ hg⟩

theorem adjacent_at [Zero V] (hg : 0 < g) (Y : Cell m P → V) (i : Fin m) (j : Fin P) :
    adjacent g Y (i,group hg j) (lane hg j) = Y (i,j) := by
  have h := index_split j.val g
  have h' : (group hg j).val*g+(lane hg j).val < P := by
    change j.val / g * g + j.val % g < P
    omega
  rw [adjacent,dite_eq_left h']
  congr 1
  exact Prod.ext rfl (Fin.ext h)

theorem write_correct (hg : 0 < g) (Y : Cell M (blocks P g) → Fin g → U)
    (Z : Cell M P → U)
    (eq : ∀ i j, Y (i,group hg j) (lane hg j) = Z (i,j)) :
    writeRows P Y = rowOrder Z := by
  unfold writeRows rowOrder concatenate
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  let a := fun j : Fin (blocks P g) => Y (i,j)
  change (concatenate a).take P = List.ofFn _
  have fit : P ≤ (concatenate a).length := by
    rw [concatenate_length]
    exact (blocks_bounds P hg).1
  apply List.ext_getElem
  · rw [List.length_take,List.length_ofFn,Nat.min_eq_left fit]
  · intro j hj hj'
    have h : j < P := by simpa using hj'
    rw [List.getElem_take,List.getElem_ofFn]
    have z := index_split j g
    exact Eq.trans (by
      have e := concatenate_entry a (group hg ⟨j,h⟩) (lane hg ⟨j,h⟩)
        (by simp only [group,lane,z]; omega)
      simp only [group,lane,z] at e
      exact e) (eq i ⟨j,h⟩)

variable [IntModule U] [IntModule V] [IntModule W] (μ : Biadditive U V W)

def matrix (X : Cell M m → U) (Y : Cell m P → V) (o : Cell M P) :=
  ((List.finRange m).map (fun k => μ.apply (X (o.1,k)) (Y (k,o.2)))).sum

/-- Any implementation computing the scalar function on each lane suffices. -/
theorem columns (hg : 0 < g) (X : Cell M m → U) (Y : Cell m P → V)
    (run : (Cell M m → Fin g → U) → (Cell m (blocks P g) → Fin g → V) →
      Cell M (blocks P g) → Fin g → W)
    (ok : ∀ A B o k, run A B o k = matrix μ (fun i => A i k) (fun j => B j k) o) :
    writeRows P (run (left g X) (adjacent g Y)) = rowOrder (matrix μ X Y) := by
  apply write_correct hg
  intro i j
  rw [ok]
  simp only [matrix,left,adjacent_at]

end ThinMatmul.PackedRam
