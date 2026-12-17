import LiveGrade

/-! Full copy digits, the two shared indices and the monomial
coordinate are independent coordinates of a window. The coordinate
change below exposes the grade of precisely the copy digits. -/
namespace ThinMatmul.LiveChart
open BlockVariance ReaderPolicy.Residues ReaderResidue
noncomputable section
attribute [local instance] Lean.Grind.Semiring.natCast
variable {A B : Type} {n m : ℕ}

def byOrder (a : Schedule A) (b : Schedule B) (nd : b.entries.Nodup) (f : A → B)
    (ord : a.entries.map f = b.entries) : A ≃ B := by
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rw [← ord] at nd
    exact fun x y => List.inj_on_of_nodup_map nd (a.covers x) (a.covers y)
  · intro y
    have h := b.covers y
    rw [← ord] at h
    obtain ⟨x,_,e⟩ := List.mem_map.mp h
    exact ⟨x,e⟩

def combine (l r : List Move) : Tuple l × Tuple r ≃ Tuple (l++r) :=
  byOrder ((tuples l).pair (tuples r)) _ (tuples_nd _) (fun z => concatenate l r z.1 z.2)
    (by simp only [Schedule.pair,List.map_flatMap,List.map_map,Function.comp_def]; exact concatenate_rows l r)

theorem add (l r : List Move) (x : Tuple l) (y : Tuple r) :
    center ℝ (l++r) (combine l r (x,y)) = center ℝ l x + center ℝ r y :=
  concatenate_center l r x y

theorem reorder {l r : List Move} (h : l.Perm r) :
    ∃ e : Tuple l ≃ Tuple r, ∀ x, center ℝ r (e x) = center ℝ l x := by
  induction h with
  | nil => exact ⟨Equiv.refl _,fun _ => rfl⟩
  | @cons a l r _ ih =>
    obtain ⟨e,he⟩ := ih
    refine ⟨(Equiv.refl a.Slot).prodCongr e,?_⟩
    intro x
    exact congrArg (· + a.centered ℝ x.1) (he x.2)
  | swap a b l =>
    refine ⟨⟨fun x => (x.2.1,x.1,x.2.2),fun x => (x.2.1,x.1,x.2.2),
      fun _ => rfl,fun _ => rfl⟩,?_⟩
    intro x
    exact add_right_comm (center ℝ l x.2.2) (b.centered ℝ x.1) (a.centered ℝ x.2.1)
  | trans _ _ left right =>
    obtain ⟨e,he⟩ := left
    obtain ⟨f,hf⟩ := right
    exact ⟨e.trans f,fun x => (hf _).trans (he x)⟩

def labels (D : Digits n m) : D.Labels ≃ Tuple D.moves :=
  byOrder D.schedule _ (tuples_nd _) D.toTuple D.tuple_order

def bundle (D : Digits n m) : List (Shape n) → List Move
  | [] => []
  | _::ps => D.moves ++ bundle D ps

def cells : List (Shape n) → ℕ
  | [] => 1
  | p::ps => p.v * (p.w * p.L) * cells ps

def box (D : Digits n m) :
    (ps : List (Shape n)) → Physical D.Labels ps ≃ (Tuple (bundle D ps) × Fin (cells ps))
  | [] => ⟨fun _ => ((),⟨0,by exact Nat.zero_lt_one⟩),fun _ => (),fun _ => rfl,fun _ => by
      apply Prod.ext
      · rfl
      · apply Fin.ext; have : ∀ x : Fin (cells (n:=n) []), x.val = 0 := fun x => Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ x.isLt); exact (this _).trans (this _).symm⟩
  | p::ps =>
    ((((labels D).prodCongr (((Equiv.refl (Fin p.v)).prodCongr
      (finProdFinEquiv (m:=p.w) (n:=p.L))).trans finProdFinEquiv)).prodCongr
      (box D ps)).trans (Equiv.prodProdProdComm _ _ _ _)).trans
        ((combine D.moves (bundle D ps)).prodCongr finProdFinEquiv)

theorem center_box (D : Digits n m) (ps : List (Shape n)) (i : Physical D.Labels ps) :
    center ℝ (bundle D ps) (box D ps i).1 = ReaderPolicy.Residues.grade ℝ D ps i := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change center ℝ (D.moves ++ bundle D ps)
      (combine _ _ (D.toTuple i.1.1,(box D ps i.2).1)) =
      D.centeredScore ℝ i.1.1 + ReaderPolicy.Residues.grade ℝ D ps i.2
    rw [add,← Digits.centered_eq,ih]

end
end ThinMatmul.LiveChart
