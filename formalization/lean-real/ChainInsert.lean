import ChainPull
import ThinMatmul.PackedLinkSelect

/-! A nonzero insertion fixes the packed column on its leg. For a
fixed history it also determines the two returned dots uniquely. -/
namespace ThinMatmul.ChainRows
open Lean.Grind MultiTensor
open MultiState (Coord schedule schedule_nd)
open PackedHistory (Batch History all all_nd)
open PackedRestriction (Dot Row)
open PackedDigit (cross cross_nodup)
open PackedBranch (unpack unpack_mem choose choose_eq)
open Panel (total total_congr)
noncomputable section
open Classical
universe u
variable {K : Type u} [CommRing K] {s I x y : Nat}

open PackedRestriction (insertRow place Tag Slot)
open PackedHistory (numbers empty)
variable {l : List Batch}

theorem insert_bit (B : Nat) (a : Fin 3) (h : History l) (d : Dot) (w : Tag l × Slot) :
    (insertRow B a h d w : K) = 0 ∨ (insertRow B a h d w : K) = 1 := by
  unfold insertRow delta
  split
  · rw [Semiring.mul_one]
    exact PackedLink.mark_bit ..
  · exact .inl (Semiring.mul_zero _)

theorem insert_support (B : Nat) (a : Fin 3) (h : History l) (d : Dot) (w : Tag l × Slot)
    (ok : (insertRow B a h d w : K) ≠ 0) : place B h a d = w.2 := by
  apply Classical.byContradiction
  intro ne
  exact ok (by simp [insertRow,delta,ne,Semiring.mul_zero])

theorem insert_unique (B : Nat) (a : Fin 3) (h : History l) (d e : Dot) (w : Tag l × Slot)
    (f : (insertRow B a h d w : K) ≠ 0) (g : (insertRow B a h e w : K) ≠ 0) : d = e := by
  have eq := (insert_support B a h d w f).trans (insert_support B a h e w g).symm
  obtain ⟨_,rest⟩ := Prod.mk.inj eq
  obtain ⟨p,q⟩ := Prod.mk.inj rest
  exact Prod.ext p (funext fun i => Int.add_left_cancel (congrFun q i))

theorem insert_eq (l : List Batch) (u v : List Row) (hu : u.Nodup) (hv : v.Nodup)
    (B : Nat) (a : Fin 3) (w : Tag l × Slot)
    (y₁ y₂ : Coord (I*(all l).length) (x*u.length) (y*v.length) s) :
    let p := unpack l u v y₁
    let q := unpack l u v y₂
    (insertRow B a p.1 p.2.2 w : K) ≠ 0 → (insertRow B a q.1 q.2.2 w : K) ≠ 0 →
      numbers B empty p.1 a = numbers B empty q.1 a ∧
      (p.1 = q.1 → p.2.1 = q.2.1 → y₁ = y₂) := by
  intro p q f g
  have eq := (insert_support _ _ _ _ _ f).trans (insert_support _ _ _ _ _ g).symm
  refine ⟨(Prod.mk.inj eq).1,?_⟩
  intro hist mid
  rw [hist] at f
  exact unpack_inj l u v hu hv (Prod.ext hist (Prod.ext mid (insert_unique _ _ _ _ _ _ f g)))

end
end ThinMatmul.ChainRows
