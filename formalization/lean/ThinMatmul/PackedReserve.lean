import ThinMatmul.PackedReserveGrid

/-!
# A packed group with dimensions independent of the point counts

For a convolution of length P reserve P + floor(P / n^20) copies.
This is the exact integer upper limit on allowed transform orders.
Only the actual evaluation points need to be distinct. No points
in the field are required for the unused parts of the reservation.
-/
namespace ThinMatmul.PackedReserve
open Lean.Grind ThinMatmul.MultiTensor ThinMatmul.PackedRestriction
open ThinMatmul.PackedHistory (Batch)
open ThinMatmul.PackedBranch (Group Dots Shapes Job config batches times finalDots volume)
universe u
variable {K : Type u} [Field K] {B d n s H : Nat} {l : List Batch}
  {A L P R : Dimensions} {bs : List (List Job)} {V : Dots} {F G : Shapes s}

def bar (n p : Nat) := p + p / n^20

theorem bar_iff (hn : 0 < n) (p q : Nat) :
    q ≤ bar n p ↔ q * n^20 ≤ (n^20+1)*p := by
  have pos : 0 < n^20 := Nat.pow_pos hn
  have e : q ≤ bar n p ↔ q-p ≤ p / n^20 := by
    rw [Nat.sub_le_iff_le_add,Nat.add_comm,bar]
  rw [e,Nat.le_div_iff_mul_le pos,Nat.sub_mul,Nat.add_mul,Nat.one_mul,Nat.mul_comm (n^20)]
  omega

theorem bar_floor (hn : 0 < n) (p : Nat) :
    bar n p = (n^20+1)*p / n^20 := by
  have spec (q : Nat) : q ≤ bar n p ↔ q ≤ (n^20+1)*p / n^20 := by
    rw [bar_iff hn,Nat.le_div_iff_mul_le (Nat.pow_pos hn)]
  exact Nat.le_antisymm ((spec _).mp (Nat.le_refl _)) ((spec _).mpr (Nat.le_refl _))

def reserve (n : Nat) (P : Dimensions) : Dimensions := fun a i => bar n (P a i)

theorem reserve_iff (hn : 0 < n) :
    Within d P (reserve n A) ↔
      ∀ a i, i < d → P a i * n^20 ≤ (n^20+1)*A a i :=
  ⟨fun h a i hi => (bar_iff hn _ _).mp (h a i hi),
   fun h a i hi => (bar_iff hn _ _).mpr (h a i hi)⟩

noncomputable section

def gridOn (A L : Dimensions) (q : Points K P)
    (distinct : ∀ a i, i < d → Function.Injective (q a i))
    (room : Within d (plus A L) P) (cap : Within d P R) :
    Rank (grid K d A L) where
  Wire := Wire R d
  eq := inferInstance
  wires := wires R d
  distinct := wires_nd R d
  formula := (discard K cap).thenDo (gridRank A L P q d distinct room).formula

theorem unused (A L : Dimensions) (q : Points K P)
    (distinct : ∀ a i, i < d → Function.Injective (q a i))
    (room : Within d (plus A L) P) (cap : Within d P R) (z : Wire R d)
    (outside : ∀ x, embed cap x ≠ z) :
    let f := (gridOn A L q distinct room cap).formula.maps
    (∀ x, f.left x z = 0) ∧ (∀ y, f.right y z = 0) ∧ (∀ t, f.out t z = 0) :=
  discarded cap (gridRank A L P q d distinct room).formula z outside

def auxOn (B : Nat) (l : List Batch) (L : Dimensions) (q : Points K P)
    (distinct : ∀ a i, i < d → Function.Injective (q a i))
    (room : Within d (plus (sizes B l) L) P) (cap : Within d P R) :
    Rank (auxiliary K B d l L) :=
  (Rank.direct (tags B l) (tags_nd B l)).prod
    (gridOn (sizes B l) L q distinct room cap)

theorem scheduled (B : Nat) (l : List Batch) (L : Dimensions) (q : Points K P)
    (distinct : ∀ a i, i < d → Function.Injective (q a i))
    (room : Within d (plus (sizes B l) L) P) (cap : Within d P R) :
    (auxOn B l L q distinct room cap).terms = budget B d l R := by
  rw (config := {transparency := .default}) [auxOn,Rank.terms_prod]
  change (tags B l).length * (wires R d).length = _
  rw [tags_length,wire_count]
  rfl

def fixed (g : Group s H bs V F G) (I : Nat) (pos : 0 < H)
    (hb : 4 ≤ B) (enough : Wide B (batches bs) d)
    (small : ∀ b ∈ batches bs, b.s ≤ B) (L R : Dimensions) (q : Points K P)
    (distinct : ∀ a i, i < d → Function.Injective (q a i))
    (room : Within d (plus (sizes B (batches bs)) L) P) (cap : Within d P R) :
    Restriction ((config I V F).tensor K)
      ((config (((batches bs).map Batch.M).prod * (I / budget B d (batches bs) R))
        (times (finalDots H bs V) (volume d L)) G).tensor K) := by
  have f := g.byRank I pos hb enough small (auxOn B (batches bs) L q distinct room cap)
  rw [scheduled,PackedHistory.all_length,Nat.mul_comm (I / _)] at f
  exact f

def cost (n B d : Nat) (l : List Batch) (L : Dimensions) :=
  budget B d l (reserve n (plus (sizes B l) L))

def group (g : Group s H bs V F G) (I : Nat) (pos : 0 < H) (hn : 0 < n)
    (hb : 4 ≤ B) (enough : Wide B (batches bs) d)
    (small : ∀ b ∈ batches bs, b.s ≤ B) (L : Dimensions) (q : Points K P)
    (distinct : ∀ a i, i < d → Function.Injective (q a i))
    (room : Within d (plus (sizes B (batches bs)) L) P)
    (ceiling : ∀ a i, i < d → P a i * n^20 ≤ (n^20+1)*plus (sizes B (batches bs)) L a i) :
    Restriction ((config I V F).tensor K)
      ((config (((batches bs).map Batch.M).prod * (I / cost n B d (batches bs) L))
        (times (finalDots H bs V) (volume d L)) G).tensor K) :=
  fixed g I pos hb enough small L _ q distinct room ((reserve_iff hn).mpr ceiling)

end
end ThinMatmul.PackedReserve
