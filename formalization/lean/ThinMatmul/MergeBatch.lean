import ThinMatmul.GroupedRectBank
import ThinMatmul.GroupedRectCombineMaps
import ThinMatmul.IntegralListCombine

/-! Merge actual networks for cleared integral lists. The first maps
share their ordinary entry ports. To add decoded outputs, scale the
head decoder and juxtapose the two transposed maps before transposing
back. Thus the input scatter on the remaining product wires is charged
only once. A fixed integer coefficient costs one Gate.scale and one
input scatter per output, independent of its bit length. -/
namespace ThinMatmul.MergeBatch
open Lean.Grind ScanCircuit MultiTensor GroupedRect GroupedRect.Combine
open IntegralList GroupedCopies FiniteFormula Transpose
variable {I J L O : Type} {d x y z r s e f u v : Nat}

theorem size_eq (a b : Schedule I) (ha : a.entries.Nodup) (hb : b.entries.Nodup) :
    a.size = b.size :=
  ((List.perm_ext_iff_of_nodup ha hb).mpr
    (fun i => ⟨fun _ => b.covers i,fun _ => a.covers i⟩)).length_eq

theorem fork [DecidableEq I] (a : Schedule I) (ha : a.entries.Nodup)
    (C : Network Int I J) (D : Network Int I L)
    (b : Schedule O) (hb : b.entries.Nodup) (Y : (I → Int) → O → Int)
    (pick : ∀ o, (∃ j, ∀ x, C.eval x j = Y x o) ∨ (∃ l, ∀ x, D.eval x l = Y x o)) :
    ∃ V : Network Int I O, V.cost ≤ C.cost + D.cost + a.size ∧ V.eval = Y := by
  let A := Bank.start Int a ha
  obtain ⟨B,bill,ab,out⟩ := A.call C id (Bank.initial Int a ha)
  obtain ⟨E,price,be,last⟩ := B.call D id (fun i => ab _ (Bank.initial Int a ha i))
  have has (o : O) : E.Has (fun x => Y x o) := by
    rcases pick o with ⟨j,hj⟩|⟨l,hl⟩
    · simp only [← hj]
      exact be _ (out j)
    · simp only [← hl]
      exact last l
  obtain ⟨V,cost,eval⟩ := Bank.finish b hb Y has
  have init : A.N.cost = a.size := Bank.start_cost _ _ _
  exact ⟨V,by omega,eval⟩

variable [DecidableEq I] (a : Schedule I) (ha : a.entries.Nodup) (c : Int)

def scale : Network Int I I where
  Reg := I
  eqReg := inferInstance
  regs := a
  distinct := ha
  inputs := a
  outputs := a
  inDistinct := ha
  outDistinct := ha
  input := id
  output := id
  gates := a.entries.map (Gate.scale c)

theorem scaled (l : List I) (nd : l.Nodup) (X : I → Int) (j : I) :
    ((l.map (Gate.scale c)).foldl Gate.run X) j = if j ∈ l then c * X j else X j := by
  induction l generalizing X with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.foldl_cons,ih (List.nodup_cons.mp nd).2]
    by_cases h : j = i
    · subst j; simp [Gate.run,put,(List.nodup_cons.mp nd).1]
    · simp [Gate.run,put,h]

theorem scale_cost : (scale a ha c).cost = 2*a.size := by
  have aux (l : List I) : ((l.map (Gate.scale c)).map Gate.cost).sum = l.length := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,ih,List.length_cons,Nat.add_comm]; rfl
  simp only [Network.cost,scale,aux,Schedule.size]
  omega

theorem scale_apply (X : I → Int) (j : I) : (scale a ha c).eval X j = c * X j := by
  change ((a.entries.map (Gate.scale c)).foldl Gate.run (scatter id X a.entries)) j = _
  rw [scaled c _ ha,ite_eq_left (a.covers _),scatter_at a ha]
  rw [← pick a.entries ha j (a.covers _) X]
  congr 1
  apply congr_sum
  intro i _
  exact Int.mul_comm _ _

end ThinMatmul.MergeBatch

namespace ThinMatmul.MergeBatch
open Lean.Grind ScanCircuit MultiTensor GroupedRect GroupedRect.Combine
open IntegralList GroupedCopies FiniteFormula Transpose
variable {I : Type} {d x y z r s e f u v : Nat}

theorem decoders [DecidableEq I] (a : Schedule I) (ha : a.entries.Nodup)
    (C : Network Int (Fin r) I) (D : Network Int (Fin s) I) (c : Int) :
    ∃ E : Network Int (Fin (r+s)) I, E.cost ≤ C.cost + D.cost + 4*a.size ∧
      ∀ X o, E.eval X o = sumOn (List.finRange (r+s)) (fun w =>
        Fin.addCases (fun j => c * C.eval (basis j) o) (fun j => D.eval (basis j) o) w * X w) := by
  let H := Link.link C (scale a ha c)
  let Y := fun X => Fin.addCases (motive := fun _ : Fin (r+s) => Int)
    (H.transpose.eval X) (D.transpose.eval X)
  have either (w : Fin (r+s)) :
      (∃ i, ∀ X, H.transpose.eval X i = Y X w) ∨ (∃ j, ∀ X, D.transpose.eval X j = Y X w) := by
    induction w using Fin.addCases with
    | left i => exact Or.inl ⟨i,fun X => by simp [Y]⟩
    | right j => exact Or.inr ⟨j,fun X => by simp [Y]⟩
  obtain ⟨V,bill,eval⟩ := fork a ha H.transpose D.transpose (Schedule.fin (r+s))
    (List.nodup_finRange _) Y either
  let W := Bank.ports V (Schedule.fin (r+s)) (List.nodup_finRange _) id
  refine ⟨W.transpose,?_,?_⟩
  · have vn : W.inputs.size = a.size := size_eq _ _ W.inDistinct ha
    have vo : W.outputs.size = r+s := Schedule.size_fin _
    have wc : W.cost = V.cost := rfl
    have hc : H.cost = C.cost + 2*a.size := by rw [show H = _ from rfl,Link.cost,scale_cost]
    have hn : H.inputs.size = r := (size_eq _ (Schedule.fin r) H.inDistinct
      (List.nodup_finRange _)).trans (Schedule.size_fin _)
    have ho : H.outputs.size = a.size := rfl
    have dn : D.inputs.size = s := (size_eq _ (Schedule.fin s) D.inDistinct
      (List.nodup_finRange _)).trans (Schedule.size_fin _)
    have dout := size_eq _ _ D.outDistinct ha
    have hh := H.cost_transpose
    have dd := D.cost_transpose
    have ww := W.cost_transpose
    omega
  · intro X o
    rw [Network.transpose_apply]
    apply congr_sum
    intro j _
    change V.eval (basis o) j * X j = _
    rw [eval]
    induction j using Fin.addCases with
    | left i =>
      simp only [Y,Fin.addCases_left,Network.transpose_entry]
      unfold H
      rw [Link.eval,scale_apply]
    | right i => simp only [Y,Fin.addCases_right,Network.transpose_entry]

end ThinMatmul.MergeBatch

namespace ThinMatmul.MergeBatch
open Lean.Grind ScanCircuit MultiTensor GroupedRect GroupedRect.Combine
open IntegralList GroupedCopies FiniteFormula Transpose
variable {d x y z r s e f u v : Nat}

local instance : DecidableEq (Target d x y z).X :=
  inferInstanceAs (DecidableEq (Combine.Block d x y))

variable {F : ListForm Int (Target d x y z) r e} {G : ListForm Int (Target d x y z) s f}

theorem entry (C : Batch F u v) (j : Fin r) (o : Combine.Block d x z) :
    C.decode.eval (basis j) o = F.output j o := by
  rw [C.decode_ok]
  have h := pairing_basis (Schedule.fin r) (List.nodup_finRange _) j (fun t => F.output t o)
  rw [pairing_swap] at h
  exact h

theorem append (C : Batch F u v) (D : Batch G u v) (c : Int) :
    ∃ E : Batch (F.append G c) u v,
      E.first.cost ≤ C.first.cost + D.first.cost + u*v*(d*(x*y)) ∧
      E.right.cost ≤ C.right.cost + D.right.cost + d*(y*z) ∧
      E.decode.cost ≤ C.decode.cost + D.decode.cost + 4*(d*(x*z)) := by
  let Y := fun (X : Grid u v × Combine.Block d x y → Int)
      (o : Grid u v × Keys d x y (e+f)) => sumOn (blocks d x y).entries
        (fun j => (F.append G c).row o.2 j * X (o.1,j))
  have first (o : Grid u v × Keys d x y (e+f)) :
      (∃ i, ∀ X, C.first.eval X i = Y X o) ∨ (∃ j, ∀ X, D.first.eval X j = Y X o) := by
    rcases o with ⟨p,q|w⟩
    · exact Or.inl ⟨(p,.inl q),fun X => C.first_ok X p (.inl q)⟩
    · induction w using Fin.addCases with
      | left i =>
        refine Or.inl ⟨(p,.inr i),fun X => ?_⟩
        rw [C.first_ok]
        have h := F.left G c (.inr i)
        simp only [ListForm.reindex] at h
        exact congr_sum _ (fun j _ => congrArg (· * X (p,j)) (congrFun h j).symm)
      | right j =>
        refine Or.inr ⟨(p,.inr j),fun X => ?_⟩
        rw [D.first_ok]
        have h := F.right_row G c (.inr j)
        simp only [ListForm.reindex] at h
        exact congr_sum _ (fun j _ => congrArg (· * X (p,j)) (congrFun h j).symm)
  let Z := fun (X : Combine.Block d y z → Int) (w : Fin (r+s)) => sumOn (blocks d y z).entries
    (fun j => (F.append G c).right w j * X j)
  have right (w : Fin (r+s)) :
      (∃ i, ∀ X, C.right.eval X i = Z X w) ∨ (∃ j, ∀ X, D.right.eval X j = Z X w) := by
    induction w using Fin.addCases with
    | left i =>
      refine Or.inl ⟨i,fun X => ?_⟩
      simp only [Z,C.right_ok,ListForm.append,Fin.addCases_left]
    | right j =>
      refine Or.inr ⟨j,fun X => ?_⟩
      simp only [Z,D.right_ok,ListForm.append,Fin.addCases_right]
  obtain ⟨L,lc,le⟩ := fork ((grid u v).pair (blocks d x y))
    (Dense.distinct_pair _ _ grid_nd blocks_nd) C.first D.first
    ((grid u v).pair (Combine.keys d x y (e+f)))
    (Dense.distinct_pair _ _ grid_nd keys_nd) Y first
  obtain ⟨R,rc,re⟩ := fork (blocks d y z) blocks_nd C.right D.right
    (Schedule.fin (r+s)) (List.nodup_finRange _) Z right
  obtain ⟨O,oc,oe⟩ := decoders (blocks d x z) blocks_nd C.decode D.decode c
  have decode (X : Fin (r+s) → Int) (o : Combine.Block d x z) :
      O.eval X o = sumOn (List.finRange (r+s)) (fun w => (F.append G c).output w o * X w) := by
    rw [oe]
    apply congr_sum
    intro w _
    induction w using Fin.addCases <;>
      simp only [ListForm.append,Fin.addCases_left,Fin.addCases_right,entry C,entry D]
  refine ⟨⟨L,R,O,fun X p q => by rw [le]; rfl,fun X w => by rw [re],decode⟩,?_⟩
  simp only [blocks,Schedule.size_pair,Schedule.size_fin,grid_size] at lc rc oc
  exact ⟨lc,rc,oc⟩

end ThinMatmul.MergeBatch

namespace ThinMatmul.MergeBatch
open Lean.Grind ScanCircuit MultiTensor GroupedRect GroupedRect.Combine
open IntegralList GroupedCopies FiniteFormula Transpose
variable {d x y z u v : Nat}

local instance : DecidableEq (Target d x y z).X :=
  inferInstanceAs (DecidableEq (Combine.Block d x y))

theorem empty :
    ∃ C : Batch (IntegralList.merge ([] : List (Piece (Target d x y z)))) u v,
      C.first.cost = u*v*(d*(x*y)) ∧ C.right.cost = d*(y*z) ∧ C.decode.cost = 0 := by
  let s := (grid u v).pair (blocks d x y)
  have nd : s.entries.Nodup := Dense.distinct_pair _ _ grid_nd blocks_nd
  let A := Bank.start Int s nd
  let B := Bank.start Int (blocks d y z) blocks_nd
  let D := Bank.start Int (Schedule.fin 0) (List.nodup_finRange _)
  let F := IntegralList.merge ([] : List (Piece (Target d x y z)))
  let Y := fun (X : Grid u v × Combine.Block d x y → Int)
      (o : Grid u v × Keys d x y 0) => sumOn (blocks d x y).entries
        (fun j => F.row o.2 j * X (o.1,j))
  have ready (o : Grid u v × Keys d x y 0) : A.Has (fun X => Y X o) := by
    rcases o with ⟨p,j|w⟩
    · have h (X) : Y X (p,.inl j) = X (p,j) := by
        refine Eq.trans ?_ (pick _ blocks_nd j ((blocks d x y).covers j) (fun i => X (p,i)))
        apply congr_sum
        intro i _
        change (if i = j then 1 else 0) * X (p,i) = _
        simp [delta,eq_comm]
      simp only [h]
      exact Bank.initial Int s nd _
    · exact Fin.elim0 w
  obtain ⟨L,lc,le⟩ := Bank.finish ((grid u v).pair (Combine.keys d x y 0))
    (Dense.distinct_pair _ _ grid_nd keys_nd) Y ready
  obtain ⟨R,rc,_⟩ := Bank.finish (A := B) (Schedule.fin 0) (List.nodup_finRange _)
    (fun _ _ => 0) (fun _ => B.nil)
  obtain ⟨O,oc,oe⟩ := Bank.finish (A := D) (blocks d x z) blocks_nd
    (fun _ _ => 0) (fun _ => D.nil)
  refine ⟨⟨L,R,O,fun X p q => ?_,fun _ i => Fin.elim0 i,fun X o => ?_⟩,?_⟩
  · exact congrFun (congrFun le X) (p,q)
  · exact congrFun (congrFun oe X) o
  · change L.cost = _ ∧ R.cost = _ ∧ O.cost = _
    rw [lc,rc,oc]
    change s.size = _ ∧ (blocks d y z).size = _ ∧ (Schedule.fin 0).size = _
    simp [s,blocks]

/-- Sum the three network budgets independently. Only one ordinary
key per input remains, regardless of the number of pieces. -/
theorem merge (ps : List (Piece (Target d x y z)))
    (first right decode : Piece (Target d x y z) → Nat)
    (ready : ∀ p ∈ ps, ∃ C : Batch p.list u v,
      C.first.cost ≤ first p ∧ C.right.cost ≤ right p ∧ C.decode.cost ≤ decode p) :
    ∃ C : Batch (IntegralList.merge ps) u v,
      C.first.cost ≤ (ps.map first).sum + (ps.length+1)*(u*v*(d*(x*y))) ∧
      C.right.cost ≤ (ps.map right).sum + (ps.length+1)*(d*(y*z)) ∧
      C.decode.cost ≤ (ps.map decode).sum + ps.length*(4*(d*(x*z))) := by
  induction ps with
  | nil =>
    obtain ⟨C,h₁,h₂,h₃⟩ := empty (d := d) (x := x) (y := y) (z := z) (u := u) (v := v)
    exact ⟨C,by simp [h₁,h₂,h₃]⟩
  | cons p ps ih =>
    obtain ⟨C,h₁,h₂,h₃⟩ := ready p (List.mem_cons_self ..)
    obtain ⟨D,g₁,g₂,g₃⟩ := ih (fun a h => ready a (List.mem_cons_of_mem _ h))
    obtain ⟨E,k₁,k₂,k₃⟩ := append C D p.coefficient
    simp only [Nat.succ_mul,Nat.zero_mul] at g₁ g₂ g₃
    refine ⟨E,Nat.le_trans k₁ ?_,Nat.le_trans k₂ ?_,Nat.le_trans k₃ ?_⟩ <;>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.zero_mul] <;> omega

end ThinMatmul.MergeBatch

namespace ThinMatmul.MergeBatch
open Lean.Grind GroupedRect GroupedRect.Combine IntegralList GroupedCopies Transpose
variable {d x y z u v : Nat}

local instance : DecidableEq (Target d x y z).X :=
  inferInstanceAs (DecidableEq (Combine.Block d x y))

private theorem sum_bound {I : Type} (l : List I) (f : I → Nat) (b : Nat)
    (h : ∀ i ∈ l, f i ≤ b) : (l.map f).sum ≤ l.length*b := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))
      (h i (List.mem_cons_self ..))

/-- The global list has the sum of the product counts, but pays for
ordinary ports just once. This version takes the same upper bounds on
all components and measures the map overhead using the first input size. -/
theorem uniform (ps : List (Piece (Target d x y z)))
    (one : weight ps = 1) (hx : z ≤ x) (hy : z ≤ y)
    (r e L R O : Nat)
    (ready : ∀ p ∈ ps, p.products ≤ r ∧ p.extra ≤ e ∧
      ∃ C : Batch p.list u v, C.first.cost ≤ L ∧ C.right.cost ≤ R ∧ C.decode.cost ≤ O) :
    let m := d*(x*y)
    let n := ps.length
    let F := IntegralList.merge ps
    F.multiple id 1 ∧ (ps.map Piece.products).sum ≤ n*r ∧
      (Combine.keys d x y (ps.map Piece.extra).sum).size ≤ m+n*e ∧
      ∃ C : Batch F u v,
        C.first.cost ≤ n*L + (n+1)*(u*v*m) ∧
        C.right.cost ≤ n*R + (n+1)*m ∧ C.decode.cost ≤ n*O+n*(4*m) := by
  intro m n F
  have correct := combined ps
  rw [one] at correct
  have rows : d*(y*z) ≤ m := by
    rw [Nat.mul_comm y z]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hx)
  have out : d*(x*z) ≤ m := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hy)
  obtain ⟨C,l,t,o⟩ := merge (u := u) (v := v) ps (fun _ => L) (fun _ => R) (fun _ => O)
    (fun p hp => (ready p hp).2.2)
  refine ⟨correct,sum_bound ps _ r (fun p h => (ready p h).1),?_,C,?_,?_,?_⟩
  · simp only [Combine.keys,blocks,Schedule.size_either,Schedule.size_pair,Schedule.size_fin,
      FiniteFormula.grid_size]
    exact Nat.add_le_add_left (sum_bound ps _ e (fun p h => (ready p h).2.1)) m
  · exact Nat.le_trans l (Nat.add_le_add (sum_bound ps _ L (fun _ _ => Nat.le_refl _))
      (Nat.le_refl _))
  · exact Nat.le_trans t (Nat.add_le_add (sum_bound ps _ R (fun _ _ => Nat.le_refl _))
      (Nat.mul_le_mul_left _ rows))
  · exact Nat.le_trans o (Nat.add_le_add (sum_bound ps _ O (fun _ _ => Nat.le_refl _))
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ out)))

end ThinMatmul.MergeBatch
