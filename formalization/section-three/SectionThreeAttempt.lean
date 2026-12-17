import SectionThreeTap
import ScanBill
import ThinMatmul.GroupedRectBank

/-! A register implementation of one cyclic attempt. Each retained key
pays for a single polynomial matrix-vector product. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
namespace ThinMatmul.SharedScan
open Polynomial GroupedRect SectionThree Finset
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {I O : Type} {d m D : ℕ}

theorem registerRows [Fintype O] (B : Bank K I) (hm : 0 < m)
    (f : O → Fin m → Fin (D+1) → K)
    (V : (I → K) → O → Fin m → Fin (D+1) → K)
    (ins : ∀ o t k, B.Has (fun x => V x o t k)) :
    B.Builds (Fintype.card O * (8*(m*(D+1)))) (fun T => ∀ o, T.Has (fun x =>
      ∑ t, ∑ k, f o t k * V x o t k)) := by
  let e := columnIndex m (D+1)
  let op : O → Fin (m*(D+1)) → (O × Fin (m*(D+1))) × K :=
    fun o j => ((o,j),f o (e.symm j).1 (e.symm j).2)
  obtain ⟨N,_,cost,ok⟩ := Wire.tap op
  let W := fun x (a : O × Fin (m*(D+1))) => V x a.1 (e.symm a.2).1 (e.symm a.2).2
  obtain ⟨T,c,keep,res⟩ := B.call N W (fun _ => ins _ _ _)
  refine ⟨T,c.trans (Nat.add_le_add_left (cost.trans ?_) _),keep,?_⟩
  · rw [Fintype.card_prod,Fintype.card_fin,← mul_add]
    apply Nat.mul_le_mul_left
    have : 0 < m*(D+1) := by positivity
    omega
  intro o
  refine (show (fun x => N.eval (W x) o) = (fun x => ∑ t, ∑ k, f o t k * V x o t k)
    from ?_) ▸ res o
  funext x
  rw [ok,← e.sum_comp,Fintype.sum_prod_type]
  simp only [op,W,Equiv.symm_apply_apply]

variable (B : Bank K I) (hd : 0 < d) (hm : 0 < m)
    (s : Fin d → Fin m → ℝ) (A : Fin d → Fin m → Fin m → K[X])
    (hA : ∀ i y t, (A i y t).natDegree ≤ D) (a : ℕ)
    (X : (I → K) → Word d m → K)

/-- Coefficients beyond the layer's degree are already in the zero register. -/
def holds (j : ℕ) : Prop :=
  ∀ r c k, B.Has (fun x => (scan hd s (mult A) a
    (fun z => C (X x z)) j r c).coeff k)

include hm hA

theorem next_attempt {j : ℕ} (hj : j < d) (inB : holds B hd s A a X j) :
    B.Builds (4 * (Fintype.card (Keys hd s m a j) * layerWork m m D j))
      (fun T => holds T hd s A a X (j+1)) := by
  let i := axis hd (a+j)
  let O := Keys hd s m a j × Fin m × Fin ((j+1)*D+1)
  let hit := fun q : Keys hd s m a j =>
    ∃ r c h, key hd s a j r c h = q
  choose V ok using (fun x => shared_layer hd s (mult A) a (fun z => C (X x z)) hj)
  let op : O → Fin m → Fin (D+1) → K := fun o t l =>
    if l.val ≤ o.2.2.val then (A i o.2.1 t).coeff l.val else 0
  let input : (I → K) → O → Fin m → Fin (D+1) → K := fun x o t l =>
    if hit o.1 then (V x o.1 t).coeff (o.2.2.val-l.val) else 0
  have ready (o : O) (t : Fin m) (l : Fin (D+1)) : B.Has (fun x => input x o t l) := by
    by_cases h : hit o.1
    · simp only [input,ite_eq_left h]
      obtain ⟨r,c,h,eq⟩ := h
      simp only [← eq,(ok _ r c h).1]
      exact inB _ _ _
    · simp only [input,ite_eq_right h]
      exact B.nil
  obtain ⟨T,cost,keep,res⟩ := registerRows B hm op input ready
  refine ⟨T,cost.trans_eq ?_,keep,?_⟩
  · simp only [O,Fintype.card_prod,Fintype.card_fin,layerWork]
    ring
  intro r c k
  by_cases hk : (j+1)*D < k
  · have e (x : I → K) := coeff_eq_zero_of_natDegree_lt
      ((scan_degree hd s A hA a (X x) (j+1) r c).trans_lt hk)
    simp only [e]
    exact T.nil
  by_cases h : 0 ≤ ∑ u ∈ axes hd a j, s u (r u)
  · let q := key hd s a j r c h
    let o : O := (q,r i,⟨k,by omega⟩)
    have hq : hit q := ⟨r,c,h,rfl⟩
    have eq (x : I → K) : (∑ t, ∑ l, op o t l * input x o t l) =
        (scan hd s (mult A) a (fun z => C (X x z)) (j+1) r c).coeff k := by
      rw [(ok x r c h).2]
      unfold mult
      rw [layer_coeff _ _ (hA _ _) k]
      apply sum_congr rfl
      intro t _
      rw [Finset.sum_range]
      simp only [input,op,o,ite_eq_left hq,ite_mul,zero_mul]
      rfl
    exact (funext eq) ▸ res o
  · simp only [scan,ite_eq_right h,coeff_zero]
    exact T.nil

theorem attempt (ins : ∀ z, B.Has (fun x => X x z)) :
    B.Builds (4 * ∑ j ∈ range d, Fintype.card (Keys hd s m a j) * layerWork m m D j)
      (fun T => ∀ r k, T.Has (fun x =>
        (output hd s (mult A) a (fun z => C (X x z)) hm r).coeff k)) := by
  have step (n : ℕ) (hn : n ≤ d) :
      B.Builds (4 * ∑ j ∈ range n, Fintype.card (Keys hd s m a j) * layerWork m m D j)
        (fun T => holds T hd s A a X n) := by
    induction n with
    | zero =>
      refine ⟨B,by simp,B.self,?_⟩
      intro r c k
      simp only [scan,coeff_C]
      by_cases h : k = 0
      · simp only [h,ite_true]
        exact ins _
      · simp only [ite_eq_right h]
        exact B.nil
    | succ n ih =>
      obtain ⟨T,c,keep,ready⟩ := ih (by omega)
      obtain ⟨U,c',keep',ok⟩ := next_attempt T hd hm s A hA a X hn ready
      refine ⟨U,?_,Bank.thenKeep keep keep',ok⟩
      rw [sum_range_succ,Nat.mul_add,← Nat.add_assoc]
      exact c'.trans (Nat.add_le_add_right c _)
  obtain ⟨T,c,keep,ready⟩ := step d le_rfl
  exact ⟨T,c,keep,fun r k => ready r (fun _ => ⟨0,hm⟩) k⟩

end
end ThinMatmul.SharedScan
