import ThinMatmul.PolynomialSplitKernel
import ThinMatmul.PolynomialSplitQuotient

/-!
The four diagonal blocks of Lemma B.1. Write p=n+1 and a=m+1.
The same pair of reader bases handles every monomial of degree t ≤ m.
All coefficients are integral and all identities hold over abelian groups.
-/
namespace ThinMatmul.PolynomialSplit
open Lean.Grind
universe v
variable {K : Type v} [AddCommGroup K] {n b c r m t : Nat}

structure Blocks (K : Type v) (n : Nat) where
  pairs : Rows K n
  x : Poly K
  y : Poly K
  z : Poly K

instance : Add (Blocks K n) where
  add u v := ⟨u.pairs+v.pairs, u.x+v.x, u.y+v.y, u.z+v.z⟩

def Valid (b c : Nat) (w : Blocks K n) :=
  Fits b w.pairs ∧ Short b w.x ∧ Short b w.y ∧ Short c w.z

def encode (r b c : Nat) (w : Blocks K n) : Rows K (n+1) :=
  merge r n (pack b c w.x w.y w.z) w.pairs

def decode (r b c : Nat) (x : Rows K (n+1)) : Blocks K n :=
  let q := combine r n x
  ⟨coords r n x, left b q, right b c q, middle b c q⟩

theorem encode_add (r b c : Nat) (u v : Blocks K n) :
    encode r b c (u+v) = encode r b c u + encode r b c v := by
  change merge r n (pack b c (u.x+v.x) (u.y+v.y) (u.z+v.z)) (u.pairs+v.pairs) = _
  rw [pack_add, merge_add]
  rfl

theorem decode_add (r b c : Nat) (u v : Rows K (n+1)) :
    decode r b c (u+v) = decode r b c u + decode r b c v := by
  simp only [decode, coords_add, combine_add, left, low_add, right, drop_add, middle_add]
  rfl

theorem decode_encode (r : Nat) {w : Blocks K n} (hw : Valid b c w) :
    decode r b c (encode r b c w) = w := by
  simp only [encode, decode, combine_merge, coords_merge,
    pack_left hw.2.1, pack_right, pack_middle hw.2.2.2]

theorem encode_decode (r b c : Nat) (x : Rows K (n+1)) :
    encode r b c (decode r b c x) = x := by
  simp only [encode, decode, unpack, merge_coords]

theorem fits_encode (h : (n+1)*r = b+c) {w : Blocks K n} (hw : Valid b c w) :
    Fits (b+r) (encode r b c w) := by
  apply fits_merge _ hw.1
  rw [show b+(n+1)*r = 2*b+c by omega]
  exact short_pack c _ _ hw.2.2.1

theorem valid_decode (h : (n+1)*r = b+c) {x : Rows K (n+1)} (hx : Fits (b+r) x) :
    Valid b c (decode r b c x) := by
  have hq := short_combine hx
  rw [show b+(n+1)*r = 2*b+c by omega] at hq
  exact ⟨fits_coords hx, short_low b _, short_right hq, short_middle b c _⟩

/-- Both directions preserve lengths, are additive, and are mutual inverses. -/
def ReaderBasis (K : Type v) [AddCommGroup K] (n r b c : Nat) : Prop :=
  (∀ w : Blocks K n, Valid b c w →
    Fits (b+r) (encode r b c w) ∧ decode r b c (encode r b c w) = w) ∧
  (∀ x : Rows K (n+1), Fits (b+r) x →
    Valid b c (decode r b c x) ∧ encode r b c (decode r b c x) = x) ∧
  (∀ u v : Blocks K n, encode r b c (u+v) = encode r b c u + encode r b c v) ∧
  (∀ x y : Rows K (n+1), decode r b c (x+y) = decode r b c x + decode r b c y)

theorem reader_basis (h : (n+1)*r = b+c) : ReaderBasis K n r b c :=
  ⟨fun _ hw => ⟨fits_encode h hw, decode_encode r hw⟩,
    fun _ hx => ⟨valid_decode h hx, encode_decode _ _ _ _⟩, encode_add _ _ _, decode_add _ _ _⟩

/-- Lemma B.1, written with input rows and output columns. In the
first block the off-diagonal term uses only x,y,z. In the second
and third it uses only z. The last block is a transposed shift. -/
theorem four_diagonal_blocks (h : (n+1)*r = b+c+m) :
    ReaderBasis K n r b (c+m) ∧ ReaderBasis K n r (b+m) c ∧
    ∀ (t : Nat), t ≤ m → ∀ (w : Blocks K n), Valid b (c+m) w →
      let q := pack b (c+m) w.x w.y w.z
      let spill := shift t (pack b (c+m) 0 0 w.z)
      decode r (b+m) c (shiftRows t (encode r b (c+m) w)) =
        ⟨shiftRows t w.pairs + coords r n (shiftRows t (merge r n q 0)),
         shift t w.x + left (b+m) spill,
         shift t w.y + right (b+m) c spill,
         transpose c t w.z⟩ := by
  refine ⟨reader_basis (by omega), reader_basis (by omega), ?_⟩
  intro t ht w hw
  simp only [encode, decode, combine_shift, combine_merge]
  rw [coords_shift, left_shift hw.2.1 _ _ c ht, right_shift ht, middle_shift ht]

end ThinMatmul.PolynomialSplit
