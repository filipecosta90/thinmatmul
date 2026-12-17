import ThinMatmul.PackedLinkStage

/-!
Every prescribed branch is available when the layout reserves each
active reader digit. A common diagonal tag survives all residue tests,
and replacing the label tuple preserves the initial point's shape.
-/
namespace ThinMatmul.PackedLink
open Lean.Grind PackedHistory ReaderPolicy
open PackedRestriction (Tag Slot Dot Dimensions insertRow returning mark slots place tags)
open BlockVariance BlockVariance.Reader WindowShear SpareCopies Panel
attribute [local instance] Semiring.natCast
universe u
variable {K : Type u} [CommRing K] {s N B : Nat} {bs : List Batch} {l : List (Reader K N)}
noncomputable section
open Classical

theorem relabel (entry : ∀ {a : Reader K N} (_ : Cursor a l) (x y : a.D.Labels),
      a.shape x = a.shape y)
    (q : Word l) (z : Space l) : ∃ y : Space l, coordLabels (roots l) y = q := by
  induction l with
  | nil => cases q; exact ⟨z,rfl⟩
  | cons a l ih =>
    obtain ⟨y,e⟩ := ih (fun i => entry (.later a i)) q.2 z.2
    have pt : (a.shape q.1).Point := by
      rw [entry .here q.1 z.1.1]
      exact z.1.2
    exact ⟨(⟨q.1,pt⟩,y),congrArg (q.1,·) e⟩

def requested (a : Fin 3) (d : Dot) : Integers := fun b => if b = a+2 then d.1 else d.2

theorem requested_slots (B : Nat) (a : Fin 3) (w : History bs) (d : Dot) :
    let X := inputs B empty (same w)
    let Y := requested a d
    slots X Y (outputs X Y) a = place B w a d := by
  have ne : a+1 ≠ a+2 := (show ∀ i : Fin 3, i+1 ≠ i+2 by decide) a
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · change requested a d (a+2) = d.1
    rw [requested,ite_eq_left rfl]
  · funext i
    change numbers B empty w (a+1) i + requested a d (a+1) i = _
    rw [requested,ite_eq_right ne]; rfl

theorem surviving_tag (nontrivial : (1:K) ≠ 0) (hb : 4 ≤ B) (room : fits B bs)
    (P : Policy (Fin s) bs) (a : Fin 3) (w : History bs) (d : Dot) :
    ∃ t ∈ tags B bs, (mark B a (place B w a d) empty w t : K) = 1 := by
  let X := inputs B empty (same w)
  let Y := requested a d
  let u := slots X Y (outputs X Y)
  have eq : PackedRestriction.tagSum B (same empty) (same w) u = (1:K) := by
    have e := PackedRestriction.check (K:=K) hb room P empty (same w) Y
      (PackedRestriction.aligned_compat (same w) (fun _ _ => rfl))
    dsimp only at e
    rw [diagonal hb room,Semiring.natCast_one] at e
    exact e
  apply Classical.byContradiction
  intro missing
  apply nontrivial
  rw [← eq]
  apply PackedRestriction.vanish
  intro t ht
  have zero : (mark B a (place B w a d) empty w t : K) = 0 :=
    (mark_bit ..).resolve_right (fun h => missing ⟨t,ht,h⟩)
  rw [PackedRestriction.rotate _ a]
  change (mark B a (u a) empty w t : K) * _ * _ = _
  rw [show u a = _ from requested_slots B a w d,zero,Semiring.zero_mul,Semiring.zero_mul]

theorem occupied (nontrivial : (1:K) ≠ 0) (hb : 4 ≤ B)
    (room : fits B bs) (s₀ : Setup l) (P : Policy (Fin s) bs) (a : Fin 3)
    (w : History bs) (d : Dot) (cover : s₀.layout.Covers a (natural P) w) (z : Space l) :
    ∃ t ∈ tags B bs, ∃ y : Space l, weight B s₀ P a (t,place B w a d) w d y = 1 := by
  obtain ⟨t,ht,h⟩ := surviving_tag nontrivial hb room P a w d
  obtain ⟨y,e⟩ := relabel s₀.entry (s₀.layout.encoded (natural P) w) z
  have good := s₀.layout.encoded_branches a (natural P) w cover
  refine ⟨t,ht,y,?_⟩
  simp only [weight,PackedRestriction.locate,e,(classes_iff s₀ P a w _).mpr good,
    ↓reduceIte,insertRow,h,MultiTensor.delta,Semiring.mul_one]

theorem available (nontrivial : (1:K) ≠ 0) (hb : 4 ≤ B)
    (room : fits B bs) (s₀ : Setup l) (P : Policy (Fin s) bs) (a : Fin 3)
    (w : History bs) (n : Nat) (L : Dimensions) (wide : PackedRestriction.Wide B bs n)
    (d : Dot) (hd : d ∈ returning n L a) (cover : s₀.layout.Covers a (natural P) w)
    (z : Space l) :
    place B w a d ∈ PackedRestriction.positions n (PackedRestriction.sizes B bs) L a ∧
    ∃ t ∈ tags B bs, ∃ y : Space l, ∀ v,
      together B s₀ P a (t,place B w a d) n L v y = v w d y := by
  obtain ⟨t,ht,y,e⟩ := occupied nontrivial hb room s₀ P a w d cover z
  exact ⟨PackedRestriction.place_mem hb wide w a d hd,t,ht,y,fun v =>
    chosen s₀ P a _ n L v hb w d hd y (by rw [e]; exact nontrivial)⟩

end
end ThinMatmul.PackedLink
