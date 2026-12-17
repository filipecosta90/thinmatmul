import LivePhysical

/-! A window extracts a specified word of the block. The remaining
digits stay visible outside it. Assigning any injective set of live
addresses with the prescribed labels leaves an exact bijection, even
when the live addresses do not fill the returned rectangle. -/
namespace ThinMatmul.LiveChart
open BlockVariance ReaderPolicy ReaderResidue
open DyadicBlock.Dual
attribute [local instance] Lean.Grind.Semiring.natCast
noncomputable section
variable {A X : Type} {n m b P z : ℕ} {l ms : List Move} {ds : List ℕ}

abbrev Outside (l : List Move) (z : ℕ) := Tuple l × Fin z

def prepare (D : Digits n m) (ps : List (Shape n)) (e : Tuple l × Tuple (bundle D ps) ≃ Tuple ms)
    (size : z*cells ps = P) (f : Tuple ms × Fin P ≃ X) :
    Outside l z × Residues.Physical D.Labels ps ≃ X :=
  (((((Equiv.refl _).prodCongr (box D ps)).trans (Equiv.prodProdProdComm _ _ _ _)).trans
    (e.prodCongr (finProdFinEquiv.trans (finCongr size))))).trans f

theorem prepare_label (D : Digits n m) (ps : List (Shape n))
    (e : Tuple l × Tuple (bundle D ps) ≃ Tuple ms)
    (size : z*cells ps = P) (f : Tuple ms × Fin P ≃ X)
    (o : Outside l z) (i : Residues.Physical D.Labels ps) :
    (f.symm (prepare D ps e size f (o,i))).1 = e (o.1,(box D ps i).1) := by
  simp [prepare]

def outSchedule (l : List Move) (z : ℕ) : Schedule (Outside l z) :=
  (tuples l).pair (Schedule.fin z)

theorem outND (l : List Move) (z : ℕ) : (outSchedule l z).entries.Nodup :=
  Dense.distinct_pair _ _ (tuples_nd l) (List.nodup_finRange z)

variable (D : Digits n m) (ps : List (Shape n))
    (e : Tuple l × Tuple (bundle D ps) ≃ Tuple ms)
    (split : ∀ x y, center ℝ ms (e (x,y)) = center ℝ l x + center ℝ (bundle D ps) y)
    (size : z*cells ps = P) (f : Tuple ms × Fin P ≃ X)

include size in
theorem extend (a : Schedule A) (p : A ↪ Outside l z × Residues.Physical D.Labels ps)
    (q : A ↪ X) (same : ∀ t, (f.symm (q t)).1 = e ((p t).1.1,(box D ps (p t).2).1)) :
    ∃ u : Iso (Outside l z × Residues.Physical D.Labels ps) X,
      (∀ o i, (f.symm (u.run (o,i))).1 = e (o.1,(box D ps i).1)) ∧ ∀ t, u.run (p t) = q t := by
  obtain ⟨u,h,k⟩ := align a p q (fun x => (f.symm x).1) (prepare D ps e size f)
    (fun t => (prepare_label D ps e size f _ _).trans (same t).symm)
  exact ⟨u,fun o i => (h (o,i)).trans (prepare_label D ps e size f o i),k⟩

include split in
theorem score (u : Iso (Outside l z × Residues.Physical D.Labels ps) X)
    (lab : ∀ o i, (f.symm (u.run (o,i))).1 = e (o.1,(box D ps i).1))
    (o : Outside l z) (i : Residues.Physical D.Labels ps) :
    grade f (u.run (o,i)) = Residues.grade ℝ D ps i + center ℝ l o.1 := by
  rw [grade,lab,split,center_box,add_comm]

def part (K : Type) [Lean.Grind.CommRing K] (hn : 2 ≤ n) (hr : 2^b ≤ n)
    (ps : List (Shape n))
    (e : Tuple l × Tuple (bundle (alphabet b ds hr) ps) ≃ Tuple ms)
    (split : ∀ x y, center ℝ ms (e (x,y)) =
      center ℝ l x + center ℝ (bundle (alphabet b ds hr) ps) y)
    (f : Tuple ms × Fin P ≃ X) (o : Outside l z)
    (u : Iso (Outside l z × Residues.Physical (alphabet b ds hr).Labels ps) X)
    (lab : ∀ o i, (f.symm (u.run (o,i))).1 = e (o.1,(box (alphabet b ds hr) ps i).1))
    (setup : ∀ (_ : Outside l z) (x : Residues.Keys ps),
      Setup (make K b ds hn hr (Residues.shapes ps x))) :
    Residues.Part K n b ps.length (grade f) ds where
  hn := hn
  hr := hr
  ps := ps
  len := rfl
  Z := Outside l z
  z₀ := o
  zs := outSchedule _ _
  nd := outND _ _
  setup := setup
  offset c := center ℝ l c.1
  e := u
  score := score _ _ e split f u lab

end
end ThinMatmul.LiveChart
