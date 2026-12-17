import ThinMatmul.PackedRestrictionAux
import ThinMatmul.PackedRestrictionSum

/-!
Simultaneously embed all histories of a branch tree. Each summand
independently undoes sorting and cropping, inserts its convolution
indices and filters its scheduled residue copies. The three history
sums give the direct sum of the common child and its returned dots.
-/
namespace ThinMatmul.PackedRestriction
open Lean.Grind MultiTensor PackedHistory
universe u
variable {K : Type u} [CommRing K] {d B : Nat} {l : List Batch} {L : Dimensions}
  {T C : Tensor K} {R : Type} [DecidableEq R]

def historyEq : (l : List Batch) → DecidableEq (History l)
  | [] => inferInstanceAs (DecidableEq Unit)
  | w::l =>
    letI := historyEq l
    inferInstanceAs (DecidableEq (PackedHistory.Rank w × History l))

instance (l : List Batch) : DecidableEq (History l) := historyEq l

theorem aligned_legs (i j k : History l) : Aligned (legs i j k) ↔ i = j ∧ i = k := by
  constructor
  · intro e; exact ⟨e 0 1,e 0 2⟩
  · rintro ⟨rfl,rfl⟩
    have h : legs i i i = same i := legs_ext (same i)
    rw [h]
    exact fun _ _ => rfl

theorem valid_legs (a b c : Dot) (ha : a ∈ returning d L 0)
    (hb : b ∈ returning d L 1) (hc : c ∈ returning d L 2) :
    validDots d L (legs a b c) := by
  intro i
  have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases h with rfl|rfl|rfl
  · exact ha
  · exact hb
  · exact hc

namespace Tree
noncomputable section
open Classical

def embed (G : Tree l T C) (B d : Nat) (L : Dimensions) (i : History l) :
    Maps (T.prod (auxiliary K B d l L)) (C.prod (dots K d L)) :=
  (G.run i).maps.prod (insert B d L i)

theorem mixed (G : Tree l T C) (P : Policy R l)
    (hb : 4 ≤ B) (enough : Wide B l d) (small : ∀ b ∈ l, b.s ≤ B) (L : Dimensions) :
    Separates (all l) (G.embed B d L) := by
  intro i _ j _ k _ x hx y hy z hz
  obtain ⟨x1,x2⟩ := member hx
  obtain ⟨y1,y2⟩ := member hy
  obtain ⟨z1,z2⟩ := member hz
  let q := legs x.2 y.2 z.2
  let s := legs i j k
  have hq : validDots d L q := valid_legs _ _ _ x2 y2 z2
  refine (T.form_prod (auxiliary K B d l L)
    ((G.run i).maps.left x.1) ((G.run j).maps.right y.1) ((G.run k).maps.out z.1)
    ((insert B d L i).left x.2) ((insert B d L j).right y.2)
    ((insert B d L k).out z.2)).trans ?_
  change _ * auxValue B d L s q = (delta i j * delta i k) *
    (C.coeff x.1 y.1 z.1 * (dots K d L).coeff x.2 y.2 z.2)
  by_cases hit : i = j ∧ i = k
  · obtain ⟨rfl,rfl⟩ := hit
    have al : Aligned s := (aligned_legs _ _ _).mpr ⟨rfl,rfl⟩
    rw [aux_separation hb enough small P s q hq (aligned_compat s al),ite_eq_left al,
      (G.run _).valid _ x1 _ y1 _ z1]
    simp only [delta, ↓reduceIte, Semiring.one_mul]
    rfl
  · have miss : (delta i j * delta i k : K) = 0 := by
      by_cases e : i = j
      · have e' : i ≠ k := fun h => hit ⟨e,h⟩
        simp [delta,e,show j ≠ k by rwa [← e],Semiring.mul_zero]
      · simp [delta,e,Semiring.zero_mul]
    rw [miss,Semiring.zero_mul]
    by_cases ok : Compatible i j k
    · have ne : ¬Aligned s := fun h => hit ((aligned_legs _ _ _).mp h)
      rw [aux_separation hb enough small P s q hq ok,ite_eq_right ne,Semiring.mul_zero]
    · rw [G.blocked _ _ _ ok _ x1 _ y1 _ z1,Semiring.zero_mul]

/-- The packed group as a tensor restriction, with the convolution
tensor still explicit on the source side. -/
def pack (G : Tree l T C) (P : Policy R l) (hb : 4 ≤ B) (enough : Wide B l d)
    (small : ∀ b ∈ l, b.s ≤ B) (L : Dimensions) :
    Restriction (T.prod (auxiliary K B d l L))
      ((diag K (all l)).prod (C.prod (dots K d L))) :=
  simultaneous _ (all_nd l) _ (G.mixed P hb enough small L)

end
end Tree
end ThinMatmul.PackedRestriction
