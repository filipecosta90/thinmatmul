import ThinMatmul.ShortGrid

/-! Every retained ordinary key reads a distinct input entry. -/
namespace ThinMatmul.ShortGrid
open Lean.Grind ScanCircuit MultiTensor GroupedRect FiniteFormula
open GroupedRect.Combine IntegralList GroupedCopies OuterBlocks
universe w
variable {K : Type w} [CommRing K] {d x y z r e h : Nat}

local instance : DecidableEq (Target d x y z).X :=
  inferInstanceAs (DecidableEq (Combine.Block d x y))

variable (F : ListForm K (Target d x y z) r e) (fit : h*h ≤ d)

theorem entry (i j : Grid (h*x) (h*y)) :
    (trim F fit).first (.inl i) j = delta i j := by
  let c : Combine.Block d x y := (port fit (unpair i).1,(unpair i).2)
  let f := (lift (vectorOuter K fit) x y z).maps.left j
  have eq : (trim F fit).first (.inl i) j = f c := by
    refine Eq.trans ?_ (pick _ blocks_nd c ((blocks d x y).covers _) f)
    apply congr_sum
    intro t _
    change f t * F.row (.inl c) t = _
    rw [CommSemiring.mul_comm]
    have same : F.row (.inl c) t = delta c t := by
      change (if t = c then 1 else 0 : K) = _
      simp only [delta,eq_comm]
    rw [same]
  rw [eq]
  unfold f
  erw [left_entry]
  have live : slot h h c.1 = some (unpair i).1 := (slot_iff fit _ _).mpr rfl
  have tags : (unpair j).1 = (unpair i).1 ∧ (unpair j).2 = (unpair i).2 ↔ i = j := by
    constructor
    · intro h
      have same : Renaming.pack.back j = Renaming.pack.back i := Prod.ext h.2 h.1
      exact (Renaming.pack.second i).symm.trans
        ((congrArg Renaming.pack.to same.symm).trans (Renaming.pack.second j))
    · rintro rfl; exact ⟨rfl,rfl⟩
  change (reads (slot h h) (unpair j).1 c.1 : K) * delta (unpair j).2 (unpair i).2 = _
  simp only [reads,live,Option.some.injEq,delta]
  grind

theorem first_entry (i : Grid (h*x) (h*y)) (X : Grid (h*x) (h*y) → K) :
    ScanCircuit.dot (grid (h*x) (h*y)).entries (trim F fit).first (.inl i) X = X i := by
  simp only [ScanCircuit.dot,entry]
  exact pick _ grid_nd i ((grid _ _).covers _) X

theorem volume (hd : 0 < d) (x y : Nat) :
    d*(x*y) ≤ 4*((d.sqrt*x)*(d.sqrt*y)) := by
  have up := Nat.lt_succ_sqrt d
  have pos : 0 < d.sqrt := by
    by_cases eq : d.sqrt = 0
    · rw [eq] at up; omega
    · omega
  have high := Nat.mul_le_mul (show d.sqrt+1 ≤ 2*d.sqrt by omega)
    (show d.sqrt+1 ≤ 2*d.sqrt by omega)
  have less := Nat.le_trans (Nat.le_of_lt up) high
  exact Nat.le_trans (Nat.mul_le_mul_right (x*y) less) (Nat.le_of_eq (by grind))

end ThinMatmul.ShortGrid
