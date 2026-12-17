import RamCharged

/-! One word per polynomial coefficient. Group the r coefficients of
each input entry, then group consecutive entries in row order.
The reverse operation uses the existing packed stream reader. -/
set_option autoImplicit false
set_option maxHeartbeats 610000
namespace ThinMatmul.WordRAM.ResidueLayout
open PackedRam (width width_bounds lanes rowOrder)
open Straight (Grid)
variable {p r a b g : ℕ}

/-- The residue slots of an uncompressed matrix, in increasing polynomial degree. -/
def slots (x : Grid a b → Monic.V p r) (i : Grid a b) (k : Fin r) := (x i k).val

def pack (p g : ℕ) (u : Grid a b → Fin r → ℕ) :=
  stream (r*width p) g (a*b)
    (lookup (rowOrder fun i => strands (width p) (List.ofFn (u i))))

def read (p r g : ℕ) (T : List ℕ) (i : Grid a b) (k : Fin r) :=
  slice (width p) k.val (extract (r*width p) g T (i.1.val*b+i.2.val) 1)

theorem pack_slots (hp : 2 ≤ p) (g : ℕ) (x : Grid a b → Monic.V p r) :
    pack p g (slots x) = binary (Monic.digits hp r) g x := by
  simp only [pack,binary,compact,Monic.digits_bits,Monic.digits_load]; rfl

theorem read_slots (hp : 2 ≤ p) (hg : 0 < g) (x : Grid a b → Monic.V p r)
    (i : Grid a b) (k : Fin r) :
    read p r g (binary (Monic.digits hp r) g x) i k = slots x i k := by
  let : NeZero p := ⟨by omega⟩
  have bound (j : Fin r) : (x i j).val < 2^width p :=
    (ZMod.val_lt _).trans_le (width_bounds hp).1
  have data := binary_fields (Monic.digits hp r) hg x
  rw [Monic.digits_bits] at data
  apply Nat.eq_of_testBit_eq
  intro m
  by_cases hm : m < width p
  ·
    have fit : k.val*width p + m < r*width p :=
      (Nat.add_lt_add_left hm _).trans_le (by rw [←Nat.succ_mul];exact Nat.mul_le_mul_right _ k.isLt)
    have eq := extract_bit hg data (i.1.val*b+i.2.val) hg (show 0 < 1 by decide) fit
    rw [zero_mul,zero_add,add_zero,compact_at,Monic.digits_load] at eq
    rw [read,slice_bits _ _ hm,eq]
    exact strands_bit (fun j => (x i j).val) bound k hm
  · unfold read slots
    have size := Nat.pow_le_pow_right (by decide : 0 < 2) (not_lt.mp hm)
    rw [Nat.testBit_lt_two_pow ((slice_bound ..).trans_le size),
      Nat.testBit_lt_two_pow ((bound k).trans_le size)]

def Correct (s : Designer) (p r W h C D t d e f : ℕ) : Prop :=
  ∀ Q : List ℕ, Q.length = r → (∀ i < r, lookup Q i < p) →
    ∀ (x : Grid d e → Monic.V p r) (y : Grid e f → Monic.V p r),
    let g := lanes h (r*width p)
    let T := polynomial s p r W h C D t d e f Q (pack p g (slots x)) (pack p g (slots y))
    ∃ w : Grid d f → Monic.V p r,
      (∀ i k, read p r g T i k = slots w i k) ∧
      ∀ {K : Type} [CommRing K], ∀ (φ : ZMod p →+* K) (θ : K), Monic.Root φ θ Q r →
        ∀ i : Grid d f, Monic.value φ θ (w i) = ((List.finRange e).map fun j =>
          Monic.value φ θ (x (i.1,j)) * Monic.value φ θ (y (j,i.2))).sum

theorem correct {s : Designer} {W h C D t d e f k : ℕ} {hp : 2 ≤ p}
    (ok : PolynomialRun s hp r W h C D t d e f 1 k) : Correct s p r W h C D t d e f := by
  intro Q hQ fit x y
  obtain ⟨w,run,value⟩ := ok.2 Q hQ fit x y
  refine ⟨w,?_,value⟩
  intro i k
  rw [pack_slots hp,pack_slots hp,run]
  exact read_slots hp (PackedRam.lanes_pos ..) w i k

end ThinMatmul.WordRAM.ResidueLayout
