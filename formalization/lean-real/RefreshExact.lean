import RefreshShuffle
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5600
namespace ThinMatmul.Border.Refresh
open Real
noncomputable section
variable {m n k a b c i j : ℕ} {p q x y z : ℝ}
variable {s t w : List (Fin 3)} {l r : List ℕ}

def aligned (k : ℕ) (s : List (Fin 3)) (l : List ℕ) :=
  ∀ i, field i s l = k*s.count i

instance (k : ℕ) (s : List (Fin 3)) (l : List ℕ) : Decidable (aligned k s l) :=
  inferInstanceAs (Decidable (∀ i, field i s l = k*s.count i))

def boxes (k : ℕ) (s : List (Fin 3)) : Finset (List ℕ) :=
  (rows (k*s.length) s.length).filter (aligned k s)

theorem lift_count (e : s.Perm t) (k : ℕ) : (boxes k s).card ≤ (boxes k t).card := by
  obtain ⟨f,h⟩ := rearrange e
  rw [← Finset.card_image_of_injective _ h.inj]
  apply Finset.card_le_card
  intro l m
  obtain ⟨x,p,rfl⟩ := Finset.mem_image.mp m
  obtain ⟨u,v⟩ := Finset.mem_filter.mp p
  obtain ⟨len,sum,pos⟩ := row_iff.mp u
  refine Finset.mem_filter.mpr ⟨row_iff.mpr ⟨?_,?_,?_⟩,?_⟩
  · rw [(h.perm x).length_eq,len,e.length_eq]
  · rw [(h.perm x).sum_eq,sum,e.length_eq]
  · exact fun i y => pos i ((h.perm x).mem_iff.mp y)
  · intro j
    rw [h.keep x len,v j,e.count_eq j]

theorem box_count (e : s.Perm t) (k : ℕ) : (boxes k s).card = (boxes k t).card :=
  le_antisymm (lift_count e k) (lift_count e.symm k)

theorem combine {s t : List (Fin 3)} (h : l.length = s.length) (i : Fin 3) :
    field i (s++t) (l++r) = field i s l + field i t r := by
  induction s generalizing l with
  | nil => simp at h;subst l;simp [field]
  | cons j s ih =>
    cases l with
    | nil => simp at h
    | cons a l =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      rw [List.cons_append,List.cons_append,field,field,ih h,add_assoc]

theorem join (u : l ∈ boxes k s) (v : r ∈ boxes k t) : l++r ∈ boxes k (s++t) := by
  obtain ⟨a,g⟩ := Finset.mem_filter.mp u
  obtain ⟨b,h⟩ := Finset.mem_filter.mp v
  obtain ⟨e,f,z⟩ := row_iff.mp a
  obtain ⟨p,q,y⟩ := row_iff.mp b
  refine Finset.mem_filter.mpr ⟨row_iff.mpr ⟨by simp [e,p],by simp [f,q,mul_add],?_⟩,?_⟩
  · intro i m
    exact (List.mem_append.mp m).elim (z i) (y i)
  · intro i
    rw [combine e,g i,h i,List.count_append,mul_add]

theorem lengths (e : l ∈ boxes k s) : l.length = s.length :=
  (row_iff.mp (Finset.mem_filter.mp e).1).1

theorem boxes_mul (k : ℕ) (s t : List (Fin 3)) :
    (boxes k s).card*(boxes k t).card ≤ (boxes k (s++t)).card := by
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun p => p.1++p.2)
  · intro a e
    exact join (Finset.mem_product.mp e).1 (Finset.mem_product.mp e).2
  · rintro ⟨a,b⟩ u ⟨c,d⟩ v h
    have e := lengths (Finset.mem_product.mp u).1
    have f := lengths (Finset.mem_product.mp v).1
    change a.length = _ at e
    change c.length = _ at f
    have z := congrArg (List.take s.length) h
    have y := congrArg (List.drop s.length) h
    dsimp only at z y
    have l : a=c := by
      rw [← e,List.take_left,e,← f,List.take_left] at z
      exact z
    subst c
    exact Prod.ext rfl (List.append_cancel_left h)

end
end ThinMatmul.Border.Refresh
