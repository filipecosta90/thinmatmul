import ThinMatmul.SamplerGraphBudget

/-!
From a row sample with no confined sets to the incoming-edge graph
needed by the recursive code of Lemma A.2.
-/
namespace ThinMatmul.Sampler
open PacketExpansion

theorem pad {u : Nat} (s : List (Fin u)) (ns : s.Nodup) {k : Nat}
    (lo : s.length ≤ k) (hi : k ≤ u) :
    ∃ t : List (Fin u), t.Nodup ∧ t.length = k ∧ s ⊆ t := by
  let l := List.finRange u
  let outside := l.filter (fun j => decide (j ∉ s))
  have len : outside.length = u - s.length := by
    rw [show outside = _ from rfl, ← List.countP_eq_length_filter,
        miss_count (List.nodup_finRange _) ns (fun j _ => List.mem_finRange _), List.length_finRange]
  let r := outside.take (k-s.length)
  have sub : r.Sublist outside := List.take_sublist _ _
  have sub' : outside.Sublist l := List.filter_sublist
  refine ⟨s ++ r, List.nodup_append.mpr ⟨ns,sub.nodup (sub'.nodup (List.nodup_finRange _)),?_⟩,?_,?_⟩
  · intro i hi j hj eq
    have miss : j ∉ s := of_decide_eq_true (List.mem_filter.mp (sub.subset hj)).2
    exact miss (eq ▸ hi)
  · rw [List.length_append, show r.length = k-s.length from List.length_take_of_le (by omega),
        Nat.add_sub_of_le lo]
  · intro j hj; exact List.mem_append.mpr (.inl hj)

theorem repeated_count {α : Type} [DecidableEq α] (l : List α) (g : α → Nat) (i : α) :
    (l.flatMap (fun j => List.replicate (g j) j)).count i = l.count i * g i := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.flatMap_cons, List.count_append, List.count_replicate, ih, List.count_cons]
    by_cases h : j = i <;> simp [h, Nat.add_mul, Nat.add_comm]

theorem count_sum {u : Nat} (xs : List (Fin u)) :
    ((List.finRange u).map fun j => xs.count j).sum = xs.length := by
  induction xs with
  | nil => simp [List.map_const']
  | cons i xs ih =>
    have aux (l : List (Fin u)) : (l.map fun j => (i::xs).count j).sum =
        (l.map fun j => xs.count j).sum + l.count i := by
      induction l with
      | nil => simp
      | cons j l hl =>
        rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,hl,List.count_cons,
            List.count_cons]
        by_cases h : i = j <;> simp [h, Ne.symm] <;> grind
    rw [aux,ih,(List.nodup_finRange u).count]
    simp

variable {u : Nat} (g : Fin (2*u) → List (Fin u))

def incoming (j : Fin u) : List (Fin (2*u)) :=
  (List.finRange (2*u)).flatMap fun i => List.replicate ((g i).count j) i

theorem incident (i : Fin (2*u)) (j : Fin u) :
    (incoming g j).count i = (g i).count j := by
  unfold incoming
  rw [repeated_count,(List.nodup_finRange _).count]
  simp

theorem regular (hg : ∀ i, (g i).length = 16) :
    Regular (incoming g) (List.finRange u) := by
  intro i
  rw [List.count_flatMap]
  simp only [Function.comp_def, incident]
  rw [count_sum,hg]

theorem neighborhood {s : List (Fin (2*u))} {i : Fin (2*u)} (hi : i ∈ s)
    {j : Fin u} (hj : j ∈ g i) : neighbor (incoming g) s j := by
  have h : i ∈ incoming g j :=
    List.count_pos_iff.mp (by rw [incident]; exact List.count_pos_iff.mpr hj)
  apply decide_eq_true
  exact List.length_pos_iff_exists_mem.mpr ⟨i,List.mem_filter.mpr ⟨h, decide_eq_true hi⟩⟩

/-- For every even number of inputs there is a left-regular multigraph
of degree 16 expanding every set of at most 1/384 of the inputs by a
factor strictly greater than 10. -/
theorem exists_graph (u : Nat) :
    ∃ G : Fin u → List (Fin (2*u)), Regular G (List.finRange u) ∧
      Expands G (List.finRange u) := by
  by_cases zero : u = 0
  · subst u
    refine ⟨fun _ => [], ?_, ?_⟩
    · intro i; exact Fin.elim0 i
    · intro s ns pos small; omega
  obtain ⟨g, hg, expand⟩ := exists_outgoing u (Nat.pos_of_ne_zero zero)
  refine ⟨incoming g, regular g hg, ?_⟩
  intro s ns pos small
  apply Nat.lt_of_not_ge
  intro low
  rw [List.countP_eq_length_filter] at low
  obtain ⟨t,nt,len,sub⟩ := pad _ (List.filter_sublist.nodup (List.nodup_finRange u))
    low (by omega)
  apply expand s ns pos small t nt len
  intro i hi j hj
  exact sub (List.mem_filter.mpr ⟨List.mem_finRange j, neighborhood g hi hj⟩)

theorem exists_layer (u : Nat) :
    ∃ G : Fin u → List (Fin (2*u)), PacketPeeling.Layer G (List.finRange u) (2*u) := by
  obtain ⟨G,hg,hex⟩ := exists_graph u
  exact ⟨G,layer G _ hg hex⟩

end ThinMatmul.Sampler
