import SectionThreeWire
import ThinMatmul.GroupedRectLink

/-! Attach each path multiplier to one selected output of a truncated
tensor transform. The same construction with one tap per row exposes
the transposed decoder. -/
set_option autoImplicit false
namespace ThinMatmul.SectionThree.Wire
open Transpose Layer GroupedRect Polynomial
variable {K : Type} [Field K] {I O : Type} [Fintype I] [Fintype O] {L : ℕ}

noncomputable def all (A : Type) [Fintype A] : Schedule A :=
  ⟨Finset.univ.toList,fun _ => by simp⟩

theorem tap (f : O → Fin L → I × K) :
    ∃ N : Network K I O, N.outputs = all O ∧
      N.cost ≤ Fintype.card I + Fintype.card O * (3*(L+1)) ∧
      ∀ (x : I → K) o, N.eval x o = ∑ j, (f o j).2 * x (f o j).1 := by
  classical
  let s := all (I ⊕ O)
  have hs : s.entries.Nodup := Finset.nodup_toList _
  let op : Step K (I ⊕ O) L := fun a =>
    match a with
    | .inl _ => Row.single a 0
    | .inr o => ⟨(a,0),List.ofFn (fun j => (Sum.inl (f o j).1,(f o j).2)), by simp⟩
  let rows : List (I ⊕ O) := (all O).entries.map Sum.inr
  let pin : I → Dense.Reg (I ⊕ O) (I ⊕ O) := fun i => Sparse.bank false (.inl i)
  let N : Network K I O :=
    { Reg := Dense.Reg (I ⊕ O) (I ⊕ O)
      eqReg := inferInstance
      regs := Dense.regs s s
      distinct := Dense.distinct _ _ hs hs
      inputs := all I
      outputs := all O
      inDistinct := Finset.nodup_toList _
      outDistinct := Finset.nodup_toList _
      input := pin
      output := fun o => Sparse.bank true (.inr o)
      gates := Sparse.layer false op rows }
  refine ⟨N,rfl,?_,?_⟩
  · simpa only [N,Network.cost,rows,all,Schedule.size,List.length_map,
      Finset.length_toList,Finset.card_univ] using
      Nat.add_le_add_left (Sparse.layer_cost false op rows) (Fintype.card I)
  intro x o
  let v := scatter pin x (all I).entries
  have read (i : I) : v (Sparse.bank false (Sum.inl i)) = x i := by
    unfold v
    rw [scatter_at (Dense.regs s s) (Dense.distinct _ _ hs hs)]
    simp only [ScanCircuit.sumOn,all,← List.sum_toFinset _ (Finset.nodup_toList _),
      Finset.toList_toFinset]
    simp [pin,Sparse.bank,Dense.src,MultiTensor.delta,mul_ite]
  have mem : (Sum.inr o : I ⊕ O) ∈ rows := List.mem_map.mpr ⟨o,(all O).covers _,rfl⟩
  refine (Sparse.layer_output false op rows v (Sum.inr o)).trans ?_
  rw [ite_eq_left mem]
  simp only [op,Row.eval,Row.read,zero_mul,zero_add,GradedExpansion.Plan.sumOn,
    List.map_ofFn,List.sum_ofFn,Function.comp_apply,read]

variable {m n R t H d : ℕ}

def attachCost (I O d m R H t : ℕ) :=
  let s := R^d*(t+1)
  I + s*6 + s*(1 + 3*(m*(H+1)+1)*d) + (s + O*(3*(t+2)))

theorem attach (A : Fin n → Fin m → K[X]) (deg : ∀ i j, (A i j).natDegree ≤ H)
    (hm : m ≤ R) (hn : n ≤ R) (pos : 0 < m) (e : Word d m ≃ I)
    (w : O → Word d n) (path : O → K[X]) (target : O → Fin (t+1)) :
    ∃ N : Network K I O, N.outputs = all O ∧
      N.cost ≤ attachCost (Fintype.card I) (Fintype.card O) d m R H t ∧
      ∀ (x : I → K) o, N.eval x o =
        (path o * SharedScan.evaluate (fun _ => A) (w o) (fun z => C (x (e z)))).coeff
          (target o).val := by
  let get : Word d R → I := Function.extend (fun v => Fin.castLE hm ∘ v) e
    (fun _ => e (fun _ => ⟨0,pos⟩))
  let pin : Slot d R t → Fin 1 → I × K := fun a _ =>
    (get a.1,if a.2.val = 0 then 1 else 0)
  obtain ⟨B,_,cb,eb⟩ := tap pin
  obtain ⟨Y,cy,ey⟩ := compile A deg hm hn pos d t
  let out : O → Fin (t+1) → Slot d R t × K := fun o j =>
    ((Fin.castLE hn ∘ w o,⟨(target o).val-j.val,by omega⟩),
      if j.val ≤ (target o).val then (path o).coeff j.val else 0)
  obtain ⟨G,g,cg,eg⟩ := tap out
  refine ⟨Link.link (Link.link B Y) G,g,?_,?_⟩
  · rw [Link.cost,Link.cost]
    simpa only [Slot,Word,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,attachCost]
      using Nat.add_le_add (Nat.add_le_add cb cy) cg
  intro x o
  have init (c : Word d m) (j : Fin (t+1)) :
      B.eval x (Fin.castLE hm ∘ c,j) = (C (x (e c))).coeff j.val := by
    have base : get (Fin.castLE hm ∘ c) = e c :=
      (Fin.castLE_injective hm).comp_left.extend_apply _ _ c
    rw [eb]
    simp [pin,base,coeff_C,ite_mul]
  rw [Link.eval,Link.eval,eg,moved_coeff]
  simp only [out,ey _ _ init]
  let v := SharedScan.evaluate (fun _ => A) (w o) (fun z => C (x (e z)))
  change (∑ j : Fin (t+1), (if j.val ≤ (target o).val then (path o).coeff j.val else 0) *
    v.coeff ((target o).val-j.val)) = _
  rw [Fin.sum_univ_eq_sum_range (fun j => (if j ≤ (target o).val then
      (path o).coeff j else 0) * v.coeff ((target o).val-j))]
  symm
  apply Finset.sum_subset_zero_on_sdiff (Finset.range_mono (target o).isLt)
  · intro j hj
    simp only [Finset.mem_sdiff,Finset.mem_range] at hj
    rw [ite_eq_right (show ¬j ≤ (target o).val by omega),zero_mul]
  · intro j hj
    rw [ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]

end ThinMatmul.SectionThree.Wire
