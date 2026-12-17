import ThinMatmul.IntegralList

/-!
# Combining short lists on the same integer tensor

The input and output arities are arbitrary. Common input coordinates
are used directly by every term, independent of the number of scales.
-/
namespace ThinMatmul.IntegralList
open Lean.Grind MultiTensor ScanCircuit PowerFormula
variable {T : Tensor Int} [DecidableEq T.X] {r e s f : Nat}

namespace ListForm
variable (F : ListForm Int T r e) (G : ListForm Int T s f)

def reindex (i : Fin e → Fin f) : T.X ⊕ Fin e → T.X ⊕ Fin f
  | .inl j => .inl j
  | .inr t => .inr (i t)

def append (c : Int) : ListForm Int T (r+s) (e+f) where
  extra := Fin.addCases F.extra G.extra
  choose := Fin.addCases (fun w => reindex (Fin.castAdd f) (F.choose w))
    (fun w => reindex (Fin.natAdd e) (G.choose w))
  right := Fin.addCases F.right G.right
  output := Fin.addCases (fun w z => c * F.output w z) G.output

theorem left (c : Int) (j : T.X ⊕ Fin e) :
    (F.append G c).row (reindex (Fin.castAdd f) j) = F.row j := by
  cases j <;> simp only [append,reindex,row,Fin.addCases_left]

theorem right_row (c : Int) (j : T.X ⊕ Fin f) :
    (F.append G c).row (reindex (Fin.natAdd e) j) = G.row j := by
  cases j <;> simp only [append,reindex,row,Fin.addCases_right]

theorem coeff_append (c : Int) (x : T.X) (y : T.Y) (z : T.Z) :
    (F.append G c).coeff x y z = c * F.coeff x y z + G.coeff x y z := by
  have l := F.left G c
  have h := F.right_row G c
  simp only [append] at l h
  unfold coeff
  rw [IntegralCombine.split_range,sum_append,sum_map,sum_map]
  simp only [append,Fin.addCases_left,Fin.addCases_right,l,h,Int.mul_assoc,sumOn_mul]

def rank (ok : F.multiple id 1) : Rank T where
  Wire := Fin r
  eq := inferInstance
  wires := List.finRange r
  distinct := List.nodup_finRange _
  formula :=
    { maps := ⟨fun x w => F.row (F.choose w) x,fun y w => F.right w y,fun z w => F.output w z⟩
      valid := by
        intro x hx y hy z hz
        rw [diag_form _ (List.nodup_finRange _)]
        refine Eq.trans ?_ (show F.coeff x y z = _ from by simpa using ok x hx y hy z hz)
        apply congrArg (sumOn _)
        funext w
        exact Int.mul_comm _ _ }

theorem terms (ok : F.multiple id 1) : (F.rank ok).terms = r := by
  simp [Rank.terms,rank]

theorem first_list (ok : F.multiple id 1) (cover : ∀ x, x ∈ T.xs) :
    OuterBlocks.FirstList (F.rank ok) (T.xs.length+e) := by
  let rows := T.xs.map (Sum.inl (β := Fin e)) ++ (List.finRange e).map Sum.inr
  have len : rows.length = T.xs.length+e := by simp [rows]
  refine ⟨fun j => F.row (rows.get (j.cast len.symm)),?_⟩
  intro w _
  change Fin r at w
  have mem : F.choose w ∈ rows := by
    cases F.choose w <;> simp [rows,cover]
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp mem
  refine ⟨j.cast len,fun x _ => ?_⟩
  change F.row (F.choose w) x = _
  change F.row (F.choose w) x = F.row (rows.get j) x
  rw [hj]

end ListForm

structure Piece (T : Tensor Int) [DecidableEq T.X] where
  products : Nat
  extra : Nat
  list : ListForm Int T products extra
  multiplier : Int
  coefficient : Int
  correct : list.multiple id multiplier

def merge : (ps : List (Piece T)) →
    ListForm Int T (ps.map Piece.products).sum (ps.map Piece.extra).sum
  | [] => ⟨Fin.elim0,Fin.elim0,Fin.elim0,Fin.elim0⟩
  | p::ps => p.list.append (merge ps) p.coefficient

def weight (ps : List (Piece T)) := sumOn ps fun p => p.coefficient * p.multiplier

theorem combined (ps : List (Piece T)) : (merge ps).multiple id (weight ps) := by
  intro x hx y hy z hz
  induction ps with
  | nil => change 0 = 0 * _; rw [Int.zero_mul]
  | cons p ps ih =>
    change (p.list.append (merge ps) p.coefficient).coeff x y z = _
    rw [ListForm.coeff_append,p.correct x hx y hy z hz,ih]
    simp only [weight,id_eq,sumOn_cons,Int.add_mul,Int.mul_assoc]

theorem result (ps : List (Piece T)) (one : weight ps = 1) (cover : ∀ x, x ∈ T.xs) :
    ∃ R : Rank T, R.terms = (ps.map Piece.products).sum ∧
      OuterBlocks.FirstList R (T.xs.length + (ps.map Piece.extra).sum) := by
  have ok := combined ps
  rw [one] at ok
  exact ⟨_,(merge ps).terms ok,(merge ps).first_list ok cover⟩

end ThinMatmul.IntegralList
