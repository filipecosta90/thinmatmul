import BorderMerge

/-! Regroup by any finite list of state keys. Omitted keys drop their
outputs. Each selected key receives the exact sum of its multiplicities. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace ThinMatmul.Border
universe u
variable {K : Type u} [Field K] {A B D E : Tensor K} {I J : Type} {m n : ℕ}

theorem Deg.unflatten (l r : List (Tensor K)) :
    Deg (collect (l++r)) ((collect l).sum (collect r)) := by
  induction l with
  | nil => exact (Deg.extend _).trans (Deg.swap_sum ..)
  | cons x l ih =>
    rw [List.cons_append,collect,collect]
    exact ((Deg.refl x).sum ih).trans (Deg.assoc_sum ..)

theorem Deg.weaken (f : Deg A B) (h : m ≤ n) :
    Deg (A.prod (diag K n)) (B.prod (diag K m)) :=
  f.prod (Ranked.mono (Deg.refl (diag K m)) h)

theorem Deg.bundles {l : List (Tensor K)} (f : Deg (A.prod (diag K m)) (collect l))
    (I : ℕ) : Deg (A.prod (diag K I))
      (collect (l.map (fun T => T.prod (diag K (I/m))))) := by
  have u : Ranked I ((diag K m).prod (diag K (I/m))) :=
    (diag_prod ..).mono (Nat.mul_div_le I m)
  exact ((Deg.refl A).prod u).trans ((Deg.unassoc ..).trans
    ((f.keep _).trans (Deg.branchList ..)))

variable [DecidableEq J]
def bucket (key : I → J) (j : J) (l : List I) := l.filter (fun i => decide (key i = j))

def receive (key : I → J) (n : I → ℕ) (l : List I) (j : J) :=
  ((bucket key j l).map n).sum

theorem separate_bucket (key : I → J) (l : List I) {j k : J} (ne : k ≠ j) :
    bucket key k (l.filter (fun i => !decide (key i = j))) = bucket key k l := by
  unfold bucket
  rw [List.filter_filter]
  apply List.filter_congr
  intro i _
  by_cases e : key i = k
  · simp [e,ne]
  · simp [e]

theorem regroup (key : I → J) (n : I → ℕ) (l : List I) (slots : List J)
    (nd : slots.Nodup) (f : I → Tensor K) (g : J → Tensor K)
    (work : ∀ i ∈ l, key i ∈ slots → Deg (f i) ((g (key i)).prod (diag K (n i)))) :
    Deg (collect (l.map f))
      (collect (slots.map (fun j => (g j).prod (diag K (receive key n l j))))) := by
  induction slots generalizing l with
  | nil => exact Deg.void _
  | cons j rest ih =>
    let p := fun i => decide (key i = j)
    let u := l.filter p
    let v := l.filter (fun i => !p i)
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    have first : Deg (collect (u.map f)) ((g j).prod (diag K (receive key n l j))) := by
      refine Deg.pool u f n ?_
      intro i hi
      obtain ⟨hi,hit⟩ := List.mem_filter.mp hi
      have e := of_decide_eq_true hit
      rw [← e]
      exact work i hi (by simp [e])
    have last := ih v nd (fun i h hit => work i (List.mem_filter.mp h).1
      (List.mem_cons_of_mem j hit))
    have eq : rest.map (fun k => (g k).prod (diag K (receive key n v k))) =
        rest.map (fun k => (g k).prod (diag K (receive key n l k))) := by
      apply List.map_congr_left
      intro k hk
      have ne : k ≠ j := fun e => fresh (e ▸ hk)
      unfold receive
      rw [show bucket key k v = bucket key k l from separate_bucket key l ne]
    rw [eq] at last
    have rearr : (l.map f).Perm (u.map f ++ v.map f) := by
      rw [← List.map_append]
      exact (List.filter_append_perm p l).symm.map f
    exact (Deg.fromList rearr).trans ((Deg.unflatten ..).trans (first.sum last))

end ThinMatmul.Border
