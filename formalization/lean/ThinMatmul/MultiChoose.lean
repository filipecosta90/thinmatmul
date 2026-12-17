import ThinMatmul.MultiHistory

/-! Turn a partition of the multiset of factors into actual positions.
In particular, two different occurrences of an identical convolution
remain two different indices. -/
namespace ThinMatmul.MultiState
open ThinMatmul.Interpolate
variable {s l r : Nat} {D : Type}

theorem list_of_range (f : Fin s → D) :
    (List.finRange s).map f = List.ofFn f := by
  apply List.ext_getElem (by simp)
  intro i h k
  simp

theorem list_of_get (u : List D) (h : l = u.length) :
    List.ofFn (fun i : Fin l => u.get (Fin.cast h i)) = u := by
  apply List.ext_getElem (by simp [h])
  intro i hi hj
  simp

theorem preimage_order (f : Fin s → D) (a : List (Fin s)) (z : List D)
    (h : (a.map f).Perm z) : ∃ b, a.Perm b ∧ b.map f = z := by
  induction z generalizing a with
  | nil =>
    have e : a = [] := List.eq_nil_of_length_eq_zero (by simpa using h.length_eq)
    exact ⟨[],by rw [e],rfl⟩
  | cons x z ih =>
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (h.mem_iff.mpr (by simp : x ∈ x::z))
    have p := List.perm_cons_erase hi
    have q := ((p.map f).symm.trans h).cons_inv
    obtain ⟨b,hb,e⟩ := ih _ q
    exact ⟨i::b,p.trans (.cons i hb),by simp [e]⟩

theorem perm_positions (f : Fin s → D) (a : Fin l → D) (b : List D)
    (h : (List.ofFn f).Perm (List.ofFn a ++ b)) :
    ∃ π : Split s l b.length, f = π.join a b.get ∧
      ∀ g : Fin l → D, (List.ofFn (π.join g b.get)).Perm (List.ofFn g ++ b) := by
  rw [← list_of_range] at h
  obtain ⟨z,hz,e⟩ := preimage_order f _ _ h
  obtain ⟨u,v,rfl,hu,hv⟩ := List.map_eq_append_iff.mp e
  have nd := hz.nodup (List.nodup_finRange s)
  rw [List.Nodup,List.pairwise_append] at nd
  have lu : l = u.length := by simpa using (congrArg List.length hu).symm
  have lv : b.length = v.length := by simpa using (congrArg List.length hv).symm
  let U := fun i : Fin l => u.get (Fin.cast lu i)
  let V := fun j : Fin b.length => v.get (Fin.cast lv j)
  let pos := Sum.elim U V
  have inj : Function.Injective pos := by
    intro i j he
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        have h' := ((show u.Nodup from nd.1).getElem_inj).mp (show u[(Fin.cast lu i).val] = u[(Fin.cast lu j).val] from he)
        exact congrArg Sum.inl (Fin.ext h')
      | inr j => exact False.elim (nd.2.2 _ (List.get_mem u (Fin.cast lu i)) _
          (List.get_mem v (Fin.cast lv j)) he)
    | inr i =>
      cases j with
      | inl j => exact False.elim (nd.2.2 _ (List.get_mem u (Fin.cast lu j)) _
          (List.get_mem v (Fin.cast lv i)) he.symm)
      | inr j =>
        have h' := ((show v.Nodup from nd.2.1).getElem_inj).mp (show v[(Fin.cast lv i).val] = v[(Fin.cast lv j).val] from he)
        exact congrArg Sum.inr (Fin.ext h')
  have onto : ∀ i, ∃ j, pos j = i := by
    intro i
    rcases List.mem_append.mp (hz.mem_iff.mp (List.mem_finRange i)) with h | h
    · obtain ⟨j,rfl⟩ := List.get_of_mem h
      exact ⟨.inl (Fin.cast lu.symm j),rfl⟩
    · obtain ⟨j,rfl⟩ := List.get_of_mem h
      exact ⟨.inr (Fin.cast lv.symm j),rfl⟩
  let π : Split s l b.length := ⟨pos,fun i => Classical.choose (onto i),
    fun i => inj (Classical.choose_spec (onto (pos i))),fun i => Classical.choose_spec (onto i)⟩
  have uu : List.ofFn U = u := list_of_get u lu
  have vv : List.ofFn V = v := list_of_get v lv
  refine ⟨π,?_,?_⟩
  · have ha : π.first f = a := by
      apply ofFn_inj
      change List.ofFn (f ∘ U) = _
      rw [← List.map_ofFn,uu,hu]
    have hb : π.last f = b.get := by
      apply ofFn_inj
      change List.ofFn (f ∘ V) = _
      rw [← List.map_ofFn,vv,hv]
      exact (list_of_get b rfl).symm
    exact (π.join_back f).symm.trans (by rw [ha,hb])
  · intro g
    have hp := hz.map (π.join g b.get)
    rw [list_of_range,List.map_append,← uu,← vv,List.map_ofFn,List.map_ofFn] at hp
    change (List.ofFn _).Perm (List.ofFn (π.first (π.join g b.get)) ++
      List.ofFn (π.last (π.join g b.get))) at hp
    rw [Split.first_join,Split.last_join,show List.ofFn b.get = b from list_of_get b rfl] at hp
    exact hp
end ThinMatmul.MultiState
