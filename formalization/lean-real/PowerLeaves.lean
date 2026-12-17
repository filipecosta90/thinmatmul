import RationalStopBill

/-! Count calls in the pruned tree by its actual leaves. Every
unstopped node has the product of the main edges as a child, even
when that product has zero coefficient. -/
namespace ThinMatmul.RationalStop.Integer
open GradedExpansion WindowPower
universe u v
variable {K : Type u} [Lean.Grind.CommRing K] {X S : Type} {P t j d : ℕ}

private theorem forest {A : Type v} (l : List (List A × ℕ))
    (h : ∀ z ∈ l, 0 < z.1.length ∧ z.2 ≤ d*z.1.length) :
    (l ≠ [] → 0 < (l.flatMap Prod.fst).length) ∧
    (l.map Prod.snd).sum ≤ d*(l.flatMap Prod.fst).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨p,r⟩ := h a List.mem_cons_self
    obtain ⟨_,b⟩ := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    rw [List.flatMap_cons,List.length_append,Nat.mul_add,List.map_cons,List.sum_cons]
    exact ⟨fun _ => by omega,Nat.add_le_add r b⟩

theorem by_leaves (p : Plan K X t P) (h : ∀ i < j, ∀ x, p.edges i x ≠ []) (x : X) :
    0 < (trace p j x).1.length ∧ (trace p j x).2 ≤ j*(trace p j x).1.length := by
  induction j generalizing x with
  | zero => simp [trace]
  | succ j ih =>
    rw [trace]
    split
    · simp
    let l := (p.edges j x).map fun e =>
      let out := trace p j (p.prev j x e)
      (out.1.map (extend (p.mul j x e)),out.2)
    have e : l ≠ [] := by simpa [l] using h j (by omega) x
    have m : ∀ z ∈ l, 0 < z.1.length ∧ z.2 ≤ j*z.1.length := by
      intro z hz
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
      simp only [List.length_map]
      exact ih (fun i hi => h i (by omega)) _
    obtain ⟨pos,c⟩ := forest l m
    refine ⟨pos e,?_⟩
    change 1+(l.map Prod.snd).sum ≤ (j+1)*(l.flatMap Prod.fst).length
    rw [Nat.succ_mul,add_comm]
    exact Nat.add_le_add c (pos e)

theorem main_allowed (fs : List (Layer.Step K S P)) (hj : j < fs.length) (x : Tuple S t) :
    allowed (base fs) j t x (List.replicate t none) = true := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [List.replicate_succ,allowed,ih]
    simp [base,Layer.compile,Layer.edge,List.getElem?_eq_getElem hj,Layer.Row.edge]

theorem main_child (fs : List (Layer.Step K S P)) (T : ℕ → Tuple S t → Bool) (hj : j < fs.length)
    (x : Tuple S t) : (WindowPower.plan (base fs) t T).edges j x ≠ [] := by
  have he : List.replicate t (none : Option (Fin P)) ∈ (WindowPower.plan (base fs) t T).edges j x := by
    apply List.mem_filter.mpr
    refine ⟨(WeightedRows.mem_words _ _ _).mpr ⟨List.length_replicate,?_⟩,
      main_allowed fs hj x⟩
    intro a ha
    have := (List.mem_replicate.mp ha).2
    simp [this,Plan.letters]
  exact List.ne_nil_of_mem he

theorem leaf_calls {I x y k r : ℕ}
    (D : StoppedList.Data K (Tuple S t) I x y k r t P)
    (h : ∀ i < d, ∀ z, D.plan.edges i z ≠ []) :
    ((expanded D d).map Prod.snd).sum ≤ d*(D.wires d).length := by
  rw [← expanded_eq D d]
  apply (forest _ _).2
  intro z hz
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
  simp only [List.length_map]
  exact by_leaves _ h _

end ThinMatmul.RationalStop.Integer
