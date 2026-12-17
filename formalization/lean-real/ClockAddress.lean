import ClockStable

/-! Form the ordered active split from the clock. Keep the remaining
positions in inherited order. Inverse addresses are obtained by a scan,
also when one of the two lists is empty. -/
set_option maxHeartbeats 600000
set_option maxRecDepth 4200
namespace ThinMatmul.LiveCap.Computed
open MultiState PackedBranch PackedHistory ClockPlan
open RunClock (State Counts)
open ThinMatmul.Dyadic (Pair)
variable {I J : Type} {s n : ℕ} {F G : Shapes s} {j : Job} {jobs : List Job}


def pairList (l r : ℕ) := (Schedule.fin l).either (Schedule.fin r)
def plumb {l r : ℕ} (u : Fin l → Fin s) (v : Fin r → Fin s)
    (h : (List.ofFn u ++ List.ofFn v).Perm (List.finRange s)) :
    {π : Split s l r // ∀ i, π.pos (.inl i) = u i} := by
  let pos := Sum.elim u v
  let xs := pairList l r
  have order : (xs.entries.map pos).Perm (List.finRange s) := by
    simpa only [xs,pairList,Schedule.either,Schedule.fin,List.map_append,
      List.map_map,List.map_ofFn,pos,Function.comp_def,Sum.elim_inl,Sum.elim_inr,list_of_range] using h
  have nd := order.symm.nodup (List.nodup_finRange _)
  have inj : Function.Injective pos := by
    intro i j e
    exact List.inj_on_of_nodup_map nd (xs.covers i) (xs.covers j) e
  let pre (i : Fin s) := Computed.first pos i xs.entries
    (order.mem_iff.mpr (List.mem_finRange _))
  exact ⟨⟨pos,fun i => (pre i).chosen,fun i => inj (pre (pos i)).exact,
    fun i => (pre i).exact⟩,fun _ => rfl⟩

def layout (j : Job) (a : Active (Fin s) j.batch) (F : Shapes s)
    (fits : ∀ i ∈ a.roots, F i = parentAt j) :
    {u : Layout s j // u.active = a ∧ F = u.start} := by
  let keep := fun i => decide (i ∈ a.roots)
  let rest := (List.finRange s).filter (fun i => !keep i)
  have live : ((List.finRange s).filter keep).Perm a.roots := by
    apply (List.perm_ext_iff_of_nodup (List.Nodup.sublist List.filter_sublist
      (List.nodup_finRange _)) a.distinct).mpr
    intro i
    simp [keep]
  have roots : List.ofFn a.root = a.roots := list_of_get a.roots a.size.symm
  have perm : (List.ofFn a.root ++ List.ofFn rest.get).Perm (List.finRange s) := by
    rw [roots,show List.ofFn rest.get = rest from list_of_get rest rfl]
    exact (live.symm.append_right _).trans (List.filter_append_perm keep _)
  let c := plumb _ _ perm
  let π := c.val
  let H := localize j.batch j.sw ∘ F
  let u : Layout s j := ⟨_,π,π.last H⟩
  have pos : u.position = a.root := funext c.property
  have eq : u.active = a := by
    have h : u.active.roots = a.roots := by
      change (List.finRange _).map u.position = _
      rw [pos,list_of_range,roots]
    exact (show ∀ (A B : Active (Fin s) j.batch), A.roots = B.roots → A = B from by
      rintro ⟨_,_,_⟩ ⟨_,_,_⟩ rfl; rfl) _ _ h
  refine ⟨u,eq,?_⟩
  funext i
  by_cases hi : i ∈ a.roots
  · rw [fits _ hi,active_parent _ _ (by rw [eq]; exact hi)]
  simp only [Layout.start,Layout.axes,orient_shape,Function.comp_apply]
  change F i = face _ _ (π.join _ (π.last H) i)
  rw [Split.join]
  cases t : π.read i with
  | inl k =>
    apply False.elim
    apply hi
    rw [← roots,← list_of_range,← pos]
    exact List.mem_map.mpr ⟨k,List.mem_finRange k,
      show π.pos (.inl k) = i from t ▸ π.at_read i⟩
  | inr k =>
    change F i = face _ _ (H (π.pos (.inr k)))
    rw [show π.pos (.inr k) = i from t ▸ π.at_read i]
    exact (undo _ _ _).1.symm

end ThinMatmul.LiveCap.Computed
