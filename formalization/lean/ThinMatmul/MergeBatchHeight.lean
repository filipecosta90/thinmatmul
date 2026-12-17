import ThinMatmul.MergeBatch
import ThinMatmul.IntegerGates

/-! Track scalar bit lengths through all three networks of a merged
list. Only the decoder needs to reserve room for Bézout scalars. -/
namespace ThinMatmul.MergeBatchHeight
open Lean.Grind Transpose GroupedRect IntegerGates
variable {I J O T R S : Type} {b : Nat}

theorem trans (C : Network Int I O) (h : Bounded C.gates b) :
    Bounded C.transpose.gates b := by
  intro c i hi
  obtain ⟨g,hg,eq⟩ := List.mem_map.mp hi
  have mem := List.mem_reverse.mp hg
  cases g <;> simp [Gate.transpose] at eq
  obtain ⟨rfl,rfl⟩ := eq
  exact h _ _ mem

theorem move (l : List (Gate Int R)) (f : R → S) (h : Bounded l b) :
    Bounded (l.map (Link.move f)) b := by
  intro c i hi
  obtain ⟨g,hg,eq⟩ := List.mem_map.mp hi
  cases g <;> simp [Link.move] at eq
  obtain ⟨rfl,rfl⟩ := eq
  exact h _ _ hg

theorem link (C : Network Int I J) (D : Network Int J O)
    (hc : Bounded C.gates b) (hd : Bounded D.gates b) :
    Bounded (Link.link C D).gates b := by
  intro c i hi
  rcases List.mem_append.mp hi with h|h
  · rcases List.mem_append.mp h with g|g
    · exact move _ _ hc _ _ g
    · obtain ⟨j,_,eq⟩ := List.mem_map.mp g
      contradiction
  · exact move _ _ hd _ _ h

theorem graft (C : Network Int I O) (D : Network Int J T) (f : J → O)
    (hc : Bounded C.gates b) (hd : Bounded D.gates b) :
    Bounded (Bank.graft C D f).gates b :=
  link (Bank.ports C D.inputs D.inDistinct f) D hc hd

theorem fork [DecidableEq I] (a : Schedule I) (ha : a.entries.Nodup)
    (C : Network Int I J) (D : Network Int I T)
    (hc : Bounded C.gates b) (hd : Bounded D.gates b)
    (s : Schedule O) (hs : s.entries.Nodup) (Y : (I → Int) → O → Int)
    (pick : ∀ o, (∃ j, ∀ x, C.eval x j = Y x o) ∨ (∃ l, ∀ x, D.eval x l = Y x o)) :
    ∃ V : Network Int I O, V.cost ≤ C.cost + D.cost + a.size ∧ V.eval = Y ∧
      Bounded V.gates b := by
  let A := Bank.start Int a ha
  let orig := fun i => Classical.choose (Bank.initial Int a ha i)
  have init (x : I → Int) : A.N.eval x ∘ orig = x :=
    funext fun i => Classical.choose_spec (Bank.initial Int a ha i) x
  let B := Bank.graft A.N C orig
  let E := Bank.graft B D (Sum.inl ∘ orig)
  have input (x : I → Int) : B.eval x ∘ (Sum.inl ∘ orig) = x := by
    funext i
    exact (Bank.old A.N C orig x (orig i)).trans (congrFun (init x) i)
  have has (o : O) : ∃ i, ∀ x, E.eval x i = Y x o := by
    rcases pick o with ⟨j,hj⟩|⟨l,hl⟩
    · refine ⟨.inl (.inr j),fun x => ?_⟩
      unfold E B
      rw [Bank.old,Bank.fresh,init,hj]
    · refine ⟨.inr l,fun x => ?_⟩
      unfold E
      rw [Bank.fresh,input,hl]
  have clean : Bounded A.N.gates b := by
    intro c i hi
    exact False.elim (List.not_mem_nil hi)
  refine ⟨Bank.ports E s hs (fun o => Classical.choose (has o)),?_,?_,?_⟩
  · change E.cost ≤ _
    unfold E B
    rw [Bank.graft_cost,Bank.graft_cost]
    have initCost : A.N.cost = a.size := rfl
    omega
  · exact funext fun x => funext fun o => Classical.choose_spec (has o) x
  · exact graft B D (Sum.inl ∘ orig) (graft A.N C orig clean hc) hd

end ThinMatmul.MergeBatchHeight

namespace ThinMatmul.MergeBatchHeight
open IntegerGates
open MergeBatch (size_eq scale scale_apply scale_cost entry)
open Lean.Grind ScanCircuit MultiTensor GroupedRect GroupedRect.Combine
open IntegralList GroupedCopies FiniteFormula Transpose
variable {I : Type} {d x y z r s e f u v : Nat}

theorem decoders {b : Nat} [DecidableEq I] (a : Schedule I) (ha : a.entries.Nodup)
    (C : Network Int (Fin r) I) (D : Network Int (Fin s) I) (c : Int)
    (hc : Bounded C.gates b) (hd : Bounded D.gates b) (hb : c.natAbs ≤ 2^b) :
    ∃ E : Network Int (Fin (r+s)) I, E.cost ≤ C.cost + D.cost + 4*a.size ∧ Bounded E.gates b ∧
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
  have sc : Bounded (scale a ha c).gates b := by
    intro k i hi
    obtain ⟨j,_,h⟩ := List.mem_map.mp hi
    cases h
    exact hb
  have hh := link _ _ hc sc
  obtain ⟨V,bill,eval,clean⟩ := fork a ha H.transpose D.transpose
    (trans _ hh) (trans _ hd) (Schedule.fin (r+s))
    (List.nodup_finRange _) Y either
  let W := Bank.ports V (Schedule.fin (r+s)) (List.nodup_finRange _) id
  refine ⟨W.transpose,?_,trans W clean,?_⟩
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

end ThinMatmul.MergeBatchHeight

namespace ThinMatmul.MergeBatchHeight
open IntegerGates
open MergeBatch (size_eq scale scale_apply scale_cost entry)
open Lean.Grind ScanCircuit MultiTensor GroupedRect GroupedRect.Combine
open IntegralList GroupedCopies FiniteFormula Transpose
variable {d x y z r s e f u v : Nat}

local instance : DecidableEq (Target d x y z).X :=
  inferInstanceAs (DecidableEq (Combine.Block d x y))

variable {F : ListForm Int (Target d x y z) r e} {G : ListForm Int (Target d x y z) s f}

theorem append {l t o : Nat} (C : Batch F u v) (D : Batch G u v) (c : Int)
    (hc : Heights C l t o) (hd : Heights D l t o) (h : c.natAbs ≤ 2^o) :
    ∃ E : Batch (F.append G c) u v, Heights E l t o ∧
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
  obtain ⟨L,lc,le,lh⟩ := fork ((grid u v).pair (blocks d x y))
    (Dense.distinct_pair _ _ grid_nd blocks_nd) C.first D.first hc.1 hd.1
    ((grid u v).pair (Combine.keys d x y (e+f)))
    (Dense.distinct_pair _ _ grid_nd keys_nd) Y first
  obtain ⟨R,rc,re,rh⟩ := fork (blocks d y z) blocks_nd C.right D.right hc.2.1 hd.2.1
    (Schedule.fin (r+s)) (List.nodup_finRange _) Z right
  obtain ⟨O,oc,oh,oe⟩ := decoders (blocks d x z) blocks_nd C.decode D.decode c hc.2.2 hd.2.2 h
  have decode (X : Fin (r+s) → Int) (o : Combine.Block d x z) :
      O.eval X o = sumOn (List.finRange (r+s)) (fun w => (F.append G c).output w o * X w) := by
    rw [oe]
    apply congr_sum
    intro w _
    induction w using Fin.addCases <;>
      simp only [ListForm.append,Fin.addCases_left,Fin.addCases_right,entry C,entry D]
  refine ⟨⟨L,R,O,fun X p q => by rw [le]; rfl,fun X w => by rw [re],decode⟩,?_⟩
  simp only [blocks,Schedule.size_pair,Schedule.size_fin,grid_size] at lc rc oc
  exact ⟨⟨lh,rh,oh⟩,lc,rc,oc⟩

end ThinMatmul.MergeBatchHeight

namespace ThinMatmul.MergeBatchHeight
open IntegerGates
open MergeBatch (size_eq scale scale_apply scale_cost entry)
open Lean.Grind ScanCircuit MultiTensor GroupedRect GroupedRect.Combine
open IntegralList GroupedCopies FiniteFormula Transpose
variable {d x y z u v : Nat}

local instance : DecidableEq (Target d x y z).X :=
  inferInstanceAs (DecidableEq (Combine.Block d x y))

theorem finish {I O : Type} {A : Bank Int I} (s : Schedule O) (nd : s.entries.Nodup)
    (Y : (I → Int) → O → Int) (out : ∀ o, A.Has (fun x => Y x o))
    (b : Nat) (clean : Bounded A.N.gates b) :
    ∃ N : Network Int I O, N.cost = A.N.cost ∧ N.eval = Y ∧ Bounded N.gates b :=
  ⟨Bank.ports A.N s nd (fun o => Classical.choose (out o)),rfl,
    funext fun x => funext fun o => Classical.choose_spec (out o) x,clean⟩

theorem empty (l t o : Nat) :
    ∃ C : Batch (IntegralList.merge ([] : List (Piece (Target d x y z)))) u v, Heights C l t o ∧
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
  obtain ⟨L,lc,le,lh⟩ := finish ((grid u v).pair (Combine.keys d x y 0))
    (Dense.distinct_pair _ _ grid_nd keys_nd) Y ready l (fun _ _ hi => False.elim (List.not_mem_nil hi))
  obtain ⟨R,rc,_,rh⟩ := finish (A := B) (Schedule.fin 0) (List.nodup_finRange _)
    (fun _ _ => 0) (fun _ => B.nil) t (fun _ _ hi => False.elim (List.not_mem_nil hi))
  obtain ⟨O,oc,oe,oh⟩ := finish (A := D) (blocks d x z) blocks_nd
    (fun _ _ => 0) (fun _ => D.nil) o (fun _ _ hi => False.elim (List.not_mem_nil hi))
  refine ⟨⟨L,R,O,fun X p q => ?_,fun _ i => Fin.elim0 i,fun X o => ?_⟩,⟨lh,rh,oh⟩,?_⟩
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
    (l t o : Nat)
    (coefficient : ∀ p ∈ ps, p.coefficient.natAbs ≤ 2^o)
    (ready : ∀ p ∈ ps, ∃ C : Batch p.list u v, Heights C l t o ∧
      C.first.cost ≤ first p ∧ C.right.cost ≤ right p ∧ C.decode.cost ≤ decode p) :
    ∃ C : Batch (IntegralList.merge ps) u v, Heights C l t o ∧
      C.first.cost ≤ (ps.map first).sum + (ps.length+1)*(u*v*(d*(x*y))) ∧
      C.right.cost ≤ (ps.map right).sum + (ps.length+1)*(d*(y*z)) ∧
      C.decode.cost ≤ (ps.map decode).sum + ps.length*(4*(d*(x*z))) := by
  induction ps with
  | nil =>
    obtain ⟨C,ch,h₁,h₂,h₃⟩ := empty (d := d) (x := x) (y := y) (z := z) (u := u) (v := v) l t o
    exact ⟨C,ch,by simp [h₁,h₂,h₃]⟩
  | cons p ps ih =>
    obtain ⟨C,ch,h₁,h₂,h₃⟩ := ready p (List.mem_cons_self ..)
    obtain ⟨D,dh,g₁,g₂,g₃⟩ := ih (fun a h => coefficient a (List.mem_cons_of_mem _ h))
      (fun a h => ready a (List.mem_cons_of_mem _ h))
    obtain ⟨E,eh,k₁,k₂,k₃⟩ := append C D p.coefficient ch dh (coefficient p (List.mem_cons_self ..))
    simp only [Nat.succ_mul,Nat.zero_mul] at g₁ g₂ g₃
    refine ⟨E,eh,Nat.le_trans k₁ ?_,Nat.le_trans k₂ ?_,Nat.le_trans k₃ ?_⟩ <;>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.zero_mul] <;> omega

end ThinMatmul.MergeBatchHeight

namespace ThinMatmul.MergeBatchHeight
open IntegerGates GroupedRect GroupedRect.Combine IntegralList GroupedCopies
variable {d x y z u v : Nat}

local instance : DecidableEq (Target d x y z).X :=
  inferInstanceAs (DecidableEq (Combine.Block d x y))

/-- The merged network uses only clears, additions and subtractions.
Only the last factor depends on the bound for the Bézout coefficients. -/
theorem compile (ps : List (Piece (Target d x y z)))
    (first right decode : Piece (Target d x y z) → Nat)
    (l t o : Nat) (coefficient : ∀ p ∈ ps, p.coefficient.natAbs ≤ 2^o)
    (ready : ∀ p ∈ ps, ∃ C : Batch p.list u v, Heights C l t o ∧
      C.first.cost ≤ first p ∧ C.right.cost ≤ right p ∧ C.decode.cost ≤ decode p) :
    ∃ C : Batch (IntegralList.merge ps) u v,
      Plain C.first.gates ∧ Plain C.right.gates ∧ Plain C.decode.gates ∧
      C.first.cost ≤ (2*l+2)*((ps.map first).sum + (ps.length+1)*(u*v*(d*(x*y)))) ∧
      C.right.cost ≤ (2*t+2)*((ps.map right).sum + (ps.length+1)*(d*(y*z))) ∧
      C.decode.cost ≤ (2*o+2)*((ps.map decode).sum + ps.length*(4*(d*(x*z)))) := by
  obtain ⟨C,h,a,b,c⟩ := merge ps first right decode l t o coefficient ready
  obtain ⟨f,r,k,l₁,l₂,l₃⟩ := compileBatch C h
  exact ⟨lowerBatch C,f,r,k,Nat.le_trans l₁ (Nat.mul_le_mul_left _ a),
    Nat.le_trans l₂ (Nat.mul_le_mul_left _ b),Nat.le_trans l₃ (Nat.mul_le_mul_left _ c)⟩

end ThinMatmul.MergeBatchHeight
