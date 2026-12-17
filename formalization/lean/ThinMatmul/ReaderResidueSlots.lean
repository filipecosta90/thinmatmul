import ThinMatmul.ReaderResidueBounds
import ThinMatmul.ReaderResidueDigits
import ThinMatmul.WindowParts

/-!
# Schedules of working positions in a reader window

Each part fixes all coordinates other than the two shared indices
and the monomial within its residue. The resulting finite schedules
supply the local row bound to Window.Parts.
-/

namespace ThinMatmul.ReaderResidue
open ThinMatmul.ReaderSwap
variable {N m : Nat}

structure Shape (N : Nat) where
  d : Nat
  L : Nat
  v : Nat
  w : Nat
  positive : 0 < d
  t : Fin d
  length : L ≤ N^4*d
  first : v ≤ N^94
  second : w ≤ N^94

namespace Shape
variable (p : Shape N)

abbrev Point := Slot p.positive p.t p.v p.w p.L

def monomials : Schedule {i : Fin p.L // label p.positive i.val = p.t} where
  entries := ((List.finRange p.L).filter
    (fun i => decide (label p.positive i.val = p.t))).attach.map
      (fun i => ⟨i.val,by have h := (List.mem_filter.mp i.property).2; exact of_decide_eq_true h⟩)
  covers i := by
    have mem : i.val ∈ (List.finRange p.L).filter
        (fun j => decide (label p.positive j.val = p.t)) :=
      List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true i.property⟩
    exact List.mem_map.mpr ⟨⟨i.val,mem⟩,List.mem_attach _ _,rfl⟩

def schedule : Schedule p.Point :=
  (Schedule.fin p.v).pair ((Schedule.fin p.w).pair p.monomials)

theorem monomials_nd : p.monomials.entries.Nodup := by
  have nd : (p.monomials.entries.map Subtype.val).Nodup := by
    simp only [monomials,List.map_map,Function.comp_def,List.attach_map_subtype_val]
    exact List.Nodup.sublist List.filter_sublist (List.nodup_finRange _)
  exact List.Pairwise.of_map _ (fun _ _ ne e => ne (congrArg Subtype.val e)) nd

theorem schedule_nd : p.schedule.entries.Nodup :=
  Dense.distinct_pair _ _ (List.nodup_finRange _)
    (Dense.distinct_pair _ _ (List.nodup_finRange _) p.monomials_nd)

theorem small : p.schedule.size ≤ N^192 :=
  Nat.le_trans (list_bound (index p.positive p.t p.length)
    (index_inj p.positive p.t p.length) p.schedule.entries p.schedule_nd)
    (part_size N p.first p.second (Nat.le_refl _))

/-- The schedule bounds follow from the dyadic mesh and the two
    updated indices, including any skipped or rounded moves. -/
def ofWindow {b b₀ ℓ j L : Nat} (hN : 2 ≤ N) (lo : 2^(ℓ-1) < N)
    (hi : b ≤ b₀+ℓ) (len : L ≤ 2^(b+1)) (used : j ≤ ℓ)
    (cfg₁ cfg₂ : Nat → Nat → Pair) (bases : Nat → Nat) (pos : ∀ i, 0 < bases i)
    (t : Fin (stride ((ℓ+1)/2) b₀)) : Shape N where
  d := stride ((ℓ+1)/2) b₀
  L := L
  v := window cfg₁ bases (N^92) j
  w := window cfg₂ bases (N^92) j
  positive := stride_pos _ _
  t := t
  length := Nat.le_trans (window_length _ hi len)
    (Nat.mul_le_mul_right _ (monomial_bound hN (radii hN lo).1 (radii hN lo).2))
  first := shared_bound cfg₁ bases pos (radii hN lo).2 used
  second := shared_bound cfg₂ bases pos (radii hN lo).2 used

end Shape

def parts {X : Type} (p : X → Shape N) :
    Window.Parts (fun x => (p x).Point) (N^192) where
  rows x := (p x).schedule
  small x := (p x).small

theorem predecessor_count (D : Digits N m) (hN : 2 ≤ N)
    (p : D.Labels → Shape N) (k : Fin m) (x : D.Labels) :
    ((parts p).slots (D.near k x)).length ≤ N^197 := by
  refine Nat.le_trans ((parts p).size _) ?_
  exact Nat.le_trans (Nat.mul_le_mul_right _ (D.short hN k x))
    (Nat.le_of_eq (Nat.pow_add N 5 192).symm)

theorem predecessor_grade (D : Digits N m) (p : D.Labels → Shape N)
    (k : Fin m) (x : D.Labels) (y : Sigma (fun t => (p t).Point))
    (h : y ∈ (parts p).slots (D.near k x)) :
    D.score y.1 = D.score x + 1 :=
  D.raises _ _ _ (((parts p).mem _ _).mp h)

end ThinMatmul.ReaderResidue
