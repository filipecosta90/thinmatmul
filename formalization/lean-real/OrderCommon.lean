import OrderSupply
import OrderSpecialize
import OrderCyclic
import IntegralInitial

namespace ThinMatmul.SmoothOrders
open Population SingleRun IntegralAlgebra Finset
attribute [local instance] Lean.Grind.Semiring.natCast

/-- At each monic extension a coefficient vector consists of freely
chosen blocks of coordinates over the preceding algebra. -/
theorem free_coordinates (l : List Fourier.Order) :
    let A := Fourier.Algebra.make ℤ l
    Function.Bijective (fun x : A.E => fun i => A.D.coord i x) := by
  refine ⟨fun x y h => (Fourier.Algebra.make ℤ l).D.ext (congrFun h),?_⟩
  induction l with
  | nil =>
    change Function.Surjective (fun x : ℤ => fun _ : Fin 1 => x)
    intro f
    exact ⟨f 0,funext fun i => congrArg f (Subsingleton.elim _ _)⟩
  | cons q l ih =>
    let D := (Fourier.Algebra.make ℤ l).D
    intro f
    choose g hg using fun j : Fin q.degree => ih (fun k => f (Copies.combine j k))
    refine ⟨⟨g⟩,funext fun i => ?_⟩
    exact (congrFun (hg (Copies.major D.pos i)) (Copies.minor D.pos i)).trans
      (congrArg f (Copies.join_split D.pos i))

/-- Common Fourier orders. With no prime exclusion, take p = 2. The same free
coordinate algebra and localization serve every transform in the trace. -/
theorem common_fourier_orders {n d M p : ℕ} (a : Three n d M) (hn : 513 ≤ n)
    (hm : M^2 ≤ n) (hd : n*r n*ell n ≤ d) (hu : d ≤ n^5) (hp : p.Prime) :
    ∃ (m : ℕ) (w : needed n a.lists → ℕ) (pos : 0 < m),
      Reserved n (2^maxBits n) (lengthAt n a.lists) p m w ∧ m ≤ 2^commonBits n ∧
      Fourier.rank (orders m) ≤ m ∧
      Function.Bijective (fun x : E m => fun i => (tower m).D.coord i x) ∧
      (∀ z : ℤ, (tower m).D.coord (tower m).D.index ((tower m).D.embed z) = z) ∧
      Nonempty (Copies.Hom (E m) ℂ) ∧
      (∃ z : E m, z ^ m = 1 ∧ ∀ (x : E m) (b : ℕ), Height (orders m) x b →
        ∃ c : Fin m → ℤ, (∀ j, (c j).natAbs ≤ b) ∧
          Panel.total (List.finRange m) (fun j => z ^ j.val * (tower m).D.embed (c j)) = x) ∧
      (∀ i, ∃ ds : List (Fourier.Digit (K pos)),
        Fourier.modulus ds = w i ∧
        ds.length*ell n ≤ Nat.log 2 i.val+(26*ell n+2)*ell n ∧
        (∀ t ∈ ds, ∃ q : Part m, t = digit pos q ∧ q.size ≤ n^4*(n^26+2)) ∧
        ∀ x : SpareCopies.coords (Fourier.factors ds) → K pos, ∀ j,
          Fourier.F (Fourier.root ds) (x ∘ Fourier.encode ds) j =
            SpareCopies.tensor (Fourier.factors ds) x (Fourier.encode ds j)) ∧
      ∀ (q : Part m) (neg : Bool) (k h : ℕ), k ≤ h → ∀ i j : Fin q.size,
        ∃ u : E m, (extension pos).h.map u = (m : K pos)^h *
          (if neg then ((matrix pos q).power k).g else ((matrix pos q).power k).f)
            (Layer.delta j) i := by
  have count := distinct_lengths (gs := a.lists) hn (convolution n) fun _ hs =>
    (transform_cap a hn hm hd hu hs).2
  have span := trace_lengths a hn hm hd hu
  have space := (room_for_orders hn).2
  have hn' : 2 ≤ n := by omega
  obtain ⟨m,w,R,few⟩ := reserve_digits _ hp hn' (by positivity) space span
  refine ⟨m,w,R.1,R,R.2.2.1.trans (common_bound count),rank_bound R.1,
    free_coordinates _,(tower m).D.retract,specialization m,cyclic_height R.1,?_,?_⟩
  · intro i
    obtain ⟨lo,_,dv⟩ := R.2.2.2.1 i
    have pos := (show 0 < n^22 by positivity).trans_le (span i).1
    obtain ⟨ok,eq,len,parts⟩ := digits_spec R.1 (pos.trans_le lo) dv
    refine ⟨_,eq,?_,?_,Fourier.composite _ ok⟩
    · rw [len]
      exact (Nat.mul_le_mul_right _ (few i)).trans
        (digits_weight (ell_bounds hn').2 (ell_lower n) pos)
    · intro t ht
      obtain ⟨q,rfl⟩ := (parts t ht).2
      exact ⟨q,rfl,Initial.part_size R q⟩
  · intro q neg k h le i j
    exact ⟨_,IntegralAlgebra.clear R.1 q neg le i j⟩

end ThinMatmul.SmoothOrders
