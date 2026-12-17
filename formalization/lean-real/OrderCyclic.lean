import IntegralHeight

/-! Cyclic coordinates for the simultaneous integral Fourier algebra.
The power of the common root assigned to a basis monomial has the
monomial's exponents as its residues in the prime-power factors. -/
namespace ThinMatmul.IntegralAlgebra
open SmoothOrders Copies
open Fourier (Order)
noncomputable section

private theorem prime_to_rest (q : Order) (l : List Order)
    (ne : ∀ t ∈ l, q.p ≠ t.p) : q.size.Coprime (Fourier.common l) := by
  induction l with
  | nil => exact Nat.coprime_one_right _
  | cons t l ih =>
    have h : q.size.Coprime t.size := by
      let s := [q,t]
      exact Fourier.coprime (l:=s) ⟨q,by simp [s],q.a,le_rfl⟩
        ⟨t,by simp [s],t.a,le_rfl⟩ (ne t (by simp))
    exact h.mul_right (ih fun i hi => ne i (List.mem_cons_of_mem _ hi))

private theorem join_basis {a b r s : ℕ} (pa : 0 < a) (pb : 0 < b)
    (co : a.Coprime b) (le : r ≤ a) (ps : 0 < s) (f : Fin s → Fin b)
    (inj : Function.Injective f) :
    ∃ g : Fin (r*s) → Fin (a*b), Function.Injective g ∧
      ∀ i, (g i).val % a = (major ps i).val ∧ (g i).val % b = (f (minor ps i)).val := by
  choose g spec using fun i : Fin (r*s) => Fourier.residues_onto pa pb co
    (Fin.castLE le (major ps i), f (minor ps i))
  refine ⟨g,?_,fun i => ⟨congrArg (fun z => z.1.val) (spec i),
    congrArg (fun z => z.2.val) (spec i)⟩⟩
  intro i j eq
  have h := (spec i).symm.trans ((congrArg _ eq).trans (spec j))
  have hm : major ps i = major ps j := Fin.ext (congrArg (fun z => z.1.val) h)
  have hn := inj (congrArg Prod.snd h)
  exact (join_split ps i).symm.trans ((congrArg₂ combine hm hn).trans (join_split ps j))

theorem cyclic_basis (l : List Order) (ok : l.Pairwise (fun q t => q.p ≠ t.p)) :
    ∃ (z : (A l).E) (f : Fin (Fourier.rank l) → Fin (Fourier.common l)),
      z ^ Fourier.common l = 1 ∧ Function.Injective f ∧
      ∀ i, z ^ (f i).val = (A l).D.base i := by
  induction l with
  | nil =>
    refine ⟨1,id,?_,Function.injective_id,?_⟩
    · exact Lean.Grind.Semiring.one_pow _
    · intro i
      exact Lean.Grind.Semiring.one_pow _
  | cons q l ih =>
    obtain ⟨ne,rest⟩ := List.pairwise_cons.mp ok
    obtain ⟨z,f,hz,inj,powers⟩ := ih rest
    let D := (A l).D
    let r := Remainder q l
    have pos := D.pos.trans_le (Fourier.rank_le _)
    obtain ⟨g,unique,eq⟩ := join_basis q.size_pos pos (prime_to_rest q l ne)
      q.degree_le D.pos f inj
    have hx : r.X ^ q.size = 1 := (q.root (K:=(A l).E)).order
    have he : r.coordinates.embed z ^ Fourier.common l = 1 := by
      rw [← r.coordinates.embed_pow,hz,r.coordinates.embed_one]
    refine ⟨r.X * r.coordinates.embed z,g,?_,unique,?_⟩
    · change (r.X * r.coordinates.embed z) ^ (q.size * Fourier.common l) = 1
      rw [Lean.Grind.CommSemiring.mul_pow,Fourier.pow_mul,hx,Nat.mul_comm,Fourier.pow_mul,he,
        Lean.Grind.Semiring.one_pow,Lean.Grind.Semiring.one_pow,Lean.Grind.Semiring.one_mul]
    · intro i
      change (r.X * r.coordinates.embed z) ^ (g i).val =
        r.X ^ (major D.pos i).val * r.coordinates.embed (D.base (minor D.pos i))
      rw [Lean.Grind.CommSemiring.mul_pow,Fourier.periodic hx,Fourier.periodic he,
        (eq i).1,(eq i).2,← r.coordinates.embed_pow,powers]

theorem order_basis (m : ℕ) (hm : 0 < m) :
    ∃ (z : E m) (f : Fin (Fourier.rank (orders m)) → Fin m),
      z ^ m = 1 ∧ Function.Injective f ∧ ∀ i, z ^ (f i).val = (tower m).D.base i := by
  have ok : (orders m).Pairwise (fun q t => q.p ≠ t.p) := by
    rw [orders,List.pairwise_map]
    exact (List.nodup_iff_pairwise_ne.mp (Finset.sort_nodup _ _)).imp
      (fun {i j} h e => h (Subtype.ext e))
  have result := cyclic_basis (orders m) ok
  rw [common_eq hm] at result
  exact result

open Panel

/-- Inserting zeros at the unused powers preserves the coefficient bound. -/
theorem cyclic_coordinates {R : Type} [Lean.Grind.CommRing R] {a m b : ℕ}
    (D : Copies.Coordinates ℤ R a) (z : R) (idx : Fin a → Fin m)
    (inj : Function.Injective idx) (power : ∀ i, z ^ (idx i).val = D.base i)
    (x : R) (bits : ∀ i, (D.coord i x).natAbs ≤ b) :
    ∃ c : Fin m → ℤ, (∀ j, (c j).natAbs ≤ b) ∧
      total (List.finRange m) (fun j => z ^ j.val * D.embed (c j)) = x := by
  let c (j : Fin m) := total (List.finRange a) (fun i => if idx i = j then D.coord i x else 0)
  refine ⟨c,?_,?_⟩
  · intro j
    by_cases hit : ∃ k, idx k = j
    · obtain ⟨k,rfl⟩ := hit
      have e : c (idx k) = D.coord k x := by
        refine Eq.trans ?_ ((total_delta _ (List.nodup_finRange _) k _).trans
          (ite_eq_left (List.mem_finRange _)))
        apply total_congr
        intro i _
        by_cases h : k = i
        · subst i; simp
        · simp [h,inj.eq_iff,Ne.symm h]
      rw [e]
      exact bits k
    · have miss (i : Fin a) : idx i ≠ j := fun e => hit ⟨i,e⟩
      simp only [c,miss,ite_false,total_zero]
      exact Nat.zero_le _
  · have spread (j : Fin m) : z ^ j.val * D.embed (c j) =
        total (List.finRange a) (fun i => z ^ j.val *
          D.embed (if idx i = j then D.coord i x else 0)) := by
      unfold c
      rw [through_total _ _ D.embed D.embed_add,
        through_total _ _ (fun v => z ^ j.val * v) (Lean.Grind.Semiring.left_distrib _)]
    simp only [spread]
    rw [exchange]
    refine Eq.trans ?_ (D.expand x)
    apply total_congr
    intro i _
    refine Eq.trans ?_ ((total_delta _ (List.nodup_finRange _) (idx i) _).trans
      (ite_eq_left (List.mem_finRange _)))
    apply total_congr
    intro j _
    by_cases h : idx i = j
    · subst j; simp [power]
    · simp [h,D.embed_zero,Lean.Grind.Semiring.mul_zero]

/-- One common root gives cyclic representatives of length m for all
elements, with the same coordinate bounds as in the monic basis. -/
theorem cyclic_height {m : ℕ} (hm : 0 < m) :
    ∃ z : E m, z ^ m = 1 ∧ ∀ (x : E m) (b : ℕ), Height (orders m) x b →
      ∃ c : Fin m → ℤ, (∀ j, (c j).natAbs ≤ b) ∧
        total (List.finRange m) (fun j => z ^ j.val * (tower m).D.embed (c j)) = x := by
  obtain ⟨z,f,hz,inj,eq⟩ := order_basis m hm
  exact ⟨z,hz,fun x _ => cyclic_coordinates (tower m).D z f inj eq x⟩

end
end ThinMatmul.IntegralAlgebra
