import ThinMatmul.MergeBatchHeight

/-! Deterministic combination of integer register networks. The output map
chooses explicit ports in the two branches, including the case of zero inputs. -/
namespace ThinMatmul.BatchBuilder
open Lean.Grind Transpose GroupedRect IntegerGates MultiTensor ScanCircuit
open MergeBatch (size_eq scale scale_apply scale_cost)
variable {I O J T : Type} {r s b : Nat} [DecidableEq I]

def start (a : Schedule I) (ha : a.entries.Nodup) : Network Int I (I ⊕ Unit) :=
  (Bank.start Int a ha).N

theorem initial (a : Schedule I) (ha : a.entries.Nodup) (x : I → Int) :
    (start a ha).eval x ∘ Sum.inl = x := by
  funext i
  change scatter (fun i => Sum.inl (β := Unit) i) x a.entries (.inl i) = x i
  rw [scatter_at (a.either Dense.one) (start a ha).distinct]
  refine Eq.trans ?_ (pick _ ha i (a.covers _) x)
  apply MultiTensor.congr_sum
  intro j _
  rw [Int.mul_comm]
  simp [delta]

theorem start_zero (a : Schedule I) (ha : a.entries.Nodup) (x : I → Int) :
    (start a ha).eval x (.inr ()) = 0 := by
  change scatter (fun i => Sum.inl (β := Unit) i) x a.entries (.inr ()) = 0
  rw [scatter_at (a.either Dense.one) (start a ha).distinct]
  simp [delta,sumOn_zero]

section
variable (a : Schedule I) (ha : a.entries.Nodup)
  (C : Network Int I J) (D : Network Int I T) (p : Schedule O) (hp : p.entries.Nodup)
  (f : O → J ⊕ T)

def fork : Network Int I O :=
  let L := Bank.graft (start a ha) C Sum.inl
  let R := Bank.graft L D (Sum.inl ∘ Sum.inl)
  Bank.ports R p hp (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr ∘ f)

theorem fork_eval (x : I → Int) (j : O) :
    (fork a ha C D p hp f).eval x j = Sum.elim (C.eval x) (D.eval x) (f j) := by
  let L := Bank.graft (start a ha) C Sum.inl
  have input : L.eval x ∘ (Sum.inl ∘ Sum.inl) = x :=
    funext (fun k => (Bank.old (start a ha) C Sum.inl x (.inl k)).trans
      (congrFun (initial a ha x) k))
  change (Bank.graft L D (Sum.inl ∘ Sum.inl)).eval x
    (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr (f j)) = _
  cases f j with
  | inl i =>
    rw [Sum.elim_inl,Function.comp_apply,Bank.old]
    unfold L
    rw [Bank.fresh,initial,Sum.elim_inl]
  | inr i => rw [Sum.elim_inr,Bank.fresh,input,Sum.elim_inr]

theorem fork_bound (hc : Bounded C.gates b) (hd : Bounded D.gates b) :
    let V := fork a ha C D p hp f
    V.cost ≤ C.cost + D.cost + a.size ∧ Bounded V.gates b := by
  let A := start a ha
  let L := Bank.graft A C Sum.inl
  let R := Bank.graft L D (Sum.inl ∘ Sum.inl)
  have clean : Bounded A.gates b := fun _ _ hi => False.elim (List.not_mem_nil hi)
  change R.cost ≤ _ ∧ Bounded R.gates _
  constructor
  · unfold R L
    rw [Bank.graft_cost,Bank.graft_cost]
    have initCost : A.cost = a.size := rfl
    omega
  exact MergeBatchHeight.graft L D (Sum.inl ∘ Sum.inl)
    (MergeBatchHeight.graft A C Sum.inl clean hc) hd
end

def branch : Fin (r+s) → Fin r ⊕ Fin s := Fin.addCases Sum.inl Sum.inr

section
variable (a : Schedule I) (ha : a.entries.Nodup)
    (C : Network Int (Fin r) I) (D : Network Int (Fin s) I) (c : Int)

def decoders : Network Int (Fin (r+s)) I :=
  let H := Link.link C (scale a ha c)
  let V := fork a ha H.transpose D.transpose (Schedule.fin (r+s)) (List.nodup_finRange _) branch
  V.transpose

theorem decoders_eval (X : Fin (r+s) → Int) (o : I) :
    (decoders a ha C D c).eval X o = sumOn (List.finRange (r+s)) (fun w =>
      Fin.addCases (fun j => c * C.eval (basis j) o) (fun j => D.eval (basis j) o) w * X w) := by
  rw [decoders,Network.transpose_apply]
  apply congr_sum
  intro j _
  erw [fork_eval]
  induction j using Fin.addCases with
  | left i =>
    simp only [branch,Fin.addCases_left,Sum.elim_inl,Network.transpose_entry]
    rw [Link.eval,scale_apply]
  | right i => simp only [branch,Fin.addCases_right,Sum.elim_inr,Network.transpose_entry]

theorem decoders_bound
    (hc : Bounded C.gates b) (hd : Bounded D.gates b) (hb : c.natAbs ≤ 2^b) :
    let E := decoders a ha C D c
    E.cost ≤ C.cost + D.cost + 4*a.size ∧ Bounded E.gates b := by
  let H := Link.link C (scale a ha c)
  have sc : Bounded (scale a ha c).gates b := by
    intro k i hi
    obtain ⟨j,_,h⟩ := List.mem_map.mp hi
    cases h
    exact hb
  let V := fork a ha H.transpose D.transpose (Schedule.fin (r+s)) (List.nodup_finRange _) branch
  have hh := MergeBatchHeight.link _ _ hc sc
  obtain ⟨bill,clean⟩ := fork_bound a ha H.transpose D.transpose (Schedule.fin (r+s))
    (List.nodup_finRange _) branch (MergeBatchHeight.trans _ hh) (MergeBatchHeight.trans _ hd)
  refine ⟨?_,MergeBatchHeight.trans V clean⟩
  have vn : V.inputs.size = a.size := size_eq _ _ V.inDistinct ha
  have vo : V.outputs.size = r+s := Schedule.size_fin _
  have hc : H.cost = C.cost + 2*a.size := by rw [show H = _ from rfl,Link.cost,scale_cost]
  have hn : H.inputs.size = r := (size_eq _ (Schedule.fin r) H.inDistinct
    (List.nodup_finRange _)).trans (Schedule.size_fin _)
  have ho : H.outputs.size = a.size := rfl
  have dn : D.inputs.size = s := (size_eq _ (Schedule.fin s) D.inDistinct
    (List.nodup_finRange _)).trans (Schedule.size_fin _)
  have dout := size_eq _ _ D.outDistinct ha
  have hh := H.cost_transpose
  have dd := D.cost_transpose
  have ww := V.cost_transpose
  change V.transpose.cost ≤ _
  change V.cost ≤ H.transpose.cost + D.transpose.cost + a.size at bill
  omega
end

end ThinMatmul.BatchBuilder
