import RamPacked
import ThinMatmul.Copies
/-! The scalar template can be executed on entire matrix blocks.
The same addition addresses and product indices work at every level. -/
namespace ThinMatmul.WordRAM
open PackedRam (width width_bounds lanes lane_bits blocks blocks_bounds blocks_min)
open Finset (range)

variable {A B : Type} {s t n m N h u v C : ℕ}
variable [AddCommGroup A]
variable {g : ℕ}

open Straight
variable {I J O : Type} {a b c W : ℕ} {l : List (Digit A)} {p : Chip C}
open scoped Classical
noncomputable section

open PackedRam (rowOrder adjacent left matrix)
open Copies (major minor combine join_split)
variable {d e f : ℕ}

def splitMatrix (x : Grid (a*d) (b*e) → A) (r : Grid a b) (s : Grid d e) :=
  x (combine r.1 s.1,combine r.2 s.2)

def mergeMatrix (hd : 0 < d) (he : 0 < e) (x : Grid a b → Grid d e → A)
    (o : Grid (a*d) (b*e)) :=
  x (major hd o.1,major he o.2) (minor hd o.1,minor he o.2)

def byBlocks (d e f : ℕ) (μ : A →+ A →+ A) :
    Universal.Biadditive (Grid d e → A) (Grid e f → A) (Grid d f → A) where
  apply := matrix (bi μ)
  left x y z := by
    funext o
    simp only [matrix,bi,Pi.add_apply,map_add,AddMonoidHom.add_apply]
    induction List.finRange e with
    | nil => simp
    | cons i l ih => rw [List.map_cons,List.sum_cons,ih,List.map_cons,List.map_cons,
        List.sum_cons,List.sum_cons];ac_rfl
  right x y z := by
    funext o
    simp only [matrix,bi,Pi.add_apply,map_add]
    induction List.finRange e with
    | nil => simp
    | cons i l ih => rw [List.map_cons,List.sum_cons,ih,List.map_cons,List.map_cons,
        List.sum_cons,List.sum_cons];ac_rfl

private theorem sum_tiles (v : Fin (b*e) → A) :
    Panel.total (List.finRange b)
      (fun i => Panel.total (List.finRange e) (fun j => v (combine i j))) =
      Panel.total (List.finRange (b*e)) v := by
  let q := fun n => if h : n < b*e then v ⟨n,h⟩ else 0
  have eq (i : Fin b) (j : Fin e) : q (i.val*e+j.val) = v (combine i j) :=
    dite_eq_left (combine i j).isLt
  simp only [← eq]
  exact (Panel.total_fin b (fun i => Panel.total (List.finRange e) (fun j =>
    q (i*e+j.val)))).trans ((Panel.total_blocks b e q).trans
      (Panel.total_pad (Nat.le_refl _) v))

theorem block_product {Q : MM a b c} (ok : Q.Correct) (hd : 0 < d) (hf : 0 < f)
    (μ : A →+ A →+ A) (x : Grid (a*d) (b*e) → A) (y : Grid (b*e) (c*f) → A) :
    mergeMatrix hd hf (Q.eval (byBlocks d e f μ) (splitMatrix x) (splitMatrix y)) =
      matrix (bi μ) x y := by
  funext o
  rw [mergeMatrix,Bilinear.universal ok]
  let z := (minor hd o.1,minor hf o.2)
  let ev := Pi.evalAddMonoidHom (fun _ : Grid d f => A) z
  let q := fun i : Fin b => (byBlocks d e f μ).apply
    (splitMatrix x (major hd o.1,i)) (splitMatrix y (i,major hf o.2))
  change ev ((List.finRange b).map q).sum = _
  rw [← List.sum_map_hom]
  simp only [Function.comp_def,q,ev,z,Pi.evalAddMonoidHom_apply,byBlocks,matrix,splitMatrix,join_split]
  exact sum_tiles fun j => (bi μ).apply (x (o.1,j)) (y (j,o.2))

def encoded (l : List (Digit A)) (x : Grid a b → A) := addresses (row a b) x l

def arranged (l : List (Digit A)) (x : I → Grid d e → A) (s : Schedule I) :=
  s.entries.map (fun i => encoded l (x i))

def grab (X : List ℕ) (b : ℕ) (i j : ℕ) := lookup X (i*b+j)

theorem grab_encoded (x : Grid a b → A) (i : Fin a) (j : Fin b) :
    grab (encoded l x) b i.val j.val = load 1 (x (i,j)) l := by
  rw [grab,encoded,addresses,row_apply]
  have hi : i.val*b+j.val < (rowOrder fun o => load 1 (x o) l).length := by
    rw [PackedRam.rowOrder_length]
    exact pair_lt i.isLt j.isLt
  rw [lookup,List.getElem?_eq_getElem hi]
  exact PackedRam.concatenate_entry (fun i j => load 1 (x (i,j)) l) i j _

def partition (a b d e : ℕ) (X : List ℕ) :=
  rowOrder fun i : Grid a b => rowOrder fun j : Grid d e =>
    grab X (b*e) (i.1.val*d+j.1.val) (i.2.val*e+j.2.val)

theorem partition_encoded (x : Grid (a*d) (b*e) → A) :
    partition a b d e (encoded l x) = arranged l (splitMatrix x) (row a b) := by
  unfold partition arranged encoded addresses
  simp only [row_apply]
  apply congrArg rowOrder
  funext r
  apply congrArg rowOrder
  funext s
  simpa only [encoded,addresses,row_apply,splitMatrix,combine] using grab_encoded (l:=l) x (combine r.1 s.1) (combine r.2 s.2)

def fetchRow (n : ℕ) (X : List (List ℕ)) (i : ℕ) := X[i]?.getD (List.replicate n 0)

def merge (a b d e : ℕ) (X : List (List ℕ)) :=
  rowOrder fun i : Grid (a*d) (b*e) =>
    grab (fetchRow (d*e) X (i.1.val/d*b + i.2.val/e)) e (i.1.val%d) (i.2.val%e)

theorem merge_arranged (hd : 0 < d) (he : 0 < e) (x : Grid a b → Grid d e → A) :
    merge a b d e (arranged l x (row a b)) = encoded l (mergeMatrix hd he x) := by
  rw [merge,arranged,row_apply]
  unfold encoded addresses
  rw [row_apply]
  apply congrArg rowOrder
  funext i
  let u := major hd i.1
  let v := major he i.2
  let R := rowOrder fun j => encoded l (x j)
  have h : u.val*b+v.val < R.length := by
    rw [show R.length = a*b from PackedRam.rowOrder_length _]
    exact pair_lt u.isLt v.isLt
  have eq : fetchRow (d*e) R (u.val*b+v.val) = encoded l (x (u,v)) := by
    rw [fetchRow,List.getElem?_eq_getElem h]
    exact PackedRam.concatenate_entry (fun i j => encoded l (x (i,j))) u v _
  exact (congrArg (fun z => grab z e (i.1.val%d) (i.2.val%e)) eq).trans
    (grab_encoded (l:=l) _ (minor hd i.1) (minor he i.2))

end
end ThinMatmul.WordRAM
