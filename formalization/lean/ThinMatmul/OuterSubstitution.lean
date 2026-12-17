import ThinMatmul.OuterBlocks

/-! Substitution preserves the entire list of first forms. It only
changes their coefficients by a common linear precomposition. -/
namespace ThinMatmul.OuterBlocks
open Lean.Grind ThinMatmul.MultiTensor ThinMatmul.ScanCircuit
universe u
variable {K : Type u} [CommRing K] {a b c d x y z t e : Nat} {A B : Tensor K}

def FirstList (r : Rank A) (t : Nat) :=
  ∃ L : Fin t → A.X → K, ∀ w ∈ r.wires, ∃ i : Fin t,
    ∀ j ∈ A.xs, r.formula.maps.left j w = L i j

theorem transport {r : Rank A} (h : FirstList r t) (f : Restriction A B) :
    FirstList (r.restrict f) t := by
  obtain ⟨L,cover⟩ := h
  refine ⟨fun i j => sumOn A.xs (fun k => f.maps.left j k * L i k),?_⟩
  intro w hw
  obtain ⟨i,hi⟩ := cover w hw
  exact ⟨i,fun j _ => congr_sum _ (fun k hk => congrArg (f.maps.left j k * ·) (hi k hk))⟩

noncomputable section
open scoped Classical

def outer (r : Rank (matrix K a b c)) (pos : 0 < d) (fit : r.terms ≤ d) (x y z : Nat) :
    Restriction (simultaneous K d x y z) (matrix K (a*x) (b*y) (c*z)) :=
  (((allocate r pos fit).thenDo r.formula).keep (distinct K x y z)).thenDo (join K a b c x y z)

def combine (r : Rank (matrix K a b c)) (q : Rank (simultaneous K d x y z))
    (pos : 0 < d) (fit : r.terms ≤ d) : Rank (matrix K (a*x) (b*y) (c*z)) :=
  q.restrict (outer r pos fit x y z)

/-- Allow unused copies. A list with t first forms still suffices for
the larger product, with exactly the same number of product gates. -/
theorem combining_copies (r : Rank (matrix K a b c)) (q : Rank (simultaneous K d x y z))
    (pos : 0 < d) (fit : r.terms ≤ d) (list : FirstList q t) :
    ∃ R : Rank (matrix K (a*x) (b*y) (c*z)), R.terms = q.terms ∧ FirstList R t :=
  ⟨combine r q pos fit,rfl,transport list _⟩
end

theorem relative_count (h : a*b ≤ d) (extra : t ≤ d*(x*y)+e) :
    t ≤ (a*x)*(b*y) + (d-a*b)*(x*y) + e := by
  rw [show a*x*(b*y) = a*b*(x*y) by grind,← Nat.add_mul,
    Nat.add_sub_of_le h]
  exact extra

end ThinMatmul.OuterBlocks
