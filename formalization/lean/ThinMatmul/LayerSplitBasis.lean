import ThinMatmul.BinaryRefinement

/-! The two-block split in the four-label coordinates used by the
schedule. The ordinary rows have p+2 channels, listed in groups of
p, one and one. The quotient is the final label. -/
namespace ThinMatmul.Layer.Split
open Lean.Grind ThinMatmul.PolynomialSplit
open ThinMatmul.BinarySplit (U lift)
open ThinMatmul.BinarySplit.Refinement (collapse embed)
universe u
variable {K : Type u} [Field K] {p b c r a : Nat}

def ordinary (w : Blocks K p) : Rows K (p+2) :=
  Fin.lastCases (motive := fun _ => Poly K) w.y
    (Fin.lastCases (motive := fun _ => Poly K) w.x w.pairs)

def separate (f : Rows K (p+2)) (z : Poly K) : Blocks K p where
  pairs i := f i.castSucc.castSucc
  x := f (Fin.last p).castSucc
  y := f (Fin.last (p+1))
  z := z

omit [Field K] in
theorem joined (f : Rows K (p+2)) (z : Poly K) :
    ordinary (separate f z) = f := by
  funext i
  cases i using Fin.lastCases with
  | last => simp [ordinary,separate]
  | cast j => cases j using Fin.lastCases <;> simp [ordinary,separate]

omit [Field K] in
theorem separated (w : Blocks K p) :
    separate (ordinary w) w.z = w := by simp [separate,ordinary]

theorem ordinary_fits {w : Blocks K p} (h : Valid b c w) : Fits b (ordinary w) := by
  intro i
  cases i using Fin.lastCases with
  | last => simpa [ordinary] using h.2.2.1
  | cast j =>
    cases j using Fin.lastCases with
    | last => simpa [ordinary] using h.2.1
    | cast i => simpa [ordinary] using h.1 i

theorem separate_valid {f : Rows K (p+2)} {z : Poly K} (h : Fits b f) (g : Short c z) :
    Valid b c (separate f z) :=
  ⟨fun i => h i.castSucc.castSucc,h _,h _,g⟩

def basisEncode (r b c : Nat) (w : Blocks K p) : Rows K (p+1) :=
  U r (ordinary w) + lift r p b c w.z

theorem fits_basisEncode (size : (p+1)*r = b+c) {w : Blocks K p} (h : Valid b c w) :
    Fits (b+r) (basisEncode r b c w) :=
  (BinarySplit.U_fits r (ordinary_fits h)).add (BinarySplit.fits_lift size _)

private theorem end_ne {n : Nat} (i : Fin n) : Fin.last n ≠ i.castSucc := by
  simp [Fin.ext_iff]; omega

open ThinMatmul.BinarySplit.Refinement (channel)

theorem ordinary_source (l : Fin 4) (x : Interpolate.Local p) :
    ordinary (Interpolate.source (K := K) l x) =
      if l = 3 then 0 else BinarySplit.single (embed l x) := by
  funext i
  cases i using Fin.lastCases with
  | last =>
    rcases Interpolate.four_cases l with rfl|rfl|rfl|rfl <;>
      simp [ordinary,Interpolate.source,BinarySplit.single,embed,channel,end_ne]
  | cast j =>
    cases j using Fin.lastCases <;>
      rcases Interpolate.four_cases l with rfl|rfl|rfl|rfl <;>
      simp [ordinary,Interpolate.source,BinarySplit.single,embed,channel,Fin.castSucc_inj,end_ne,
        Ne.symm (end_ne _)]

theorem source_binary (l : Fin 4) (x : Interpolate.Local p) :
    basisEncode r b (c+a) (Interpolate.source (K := K) l x) =
      BinarySplit.source a b c r (collapse l) (embed l x) := by
  have uz : U r (0 : Rows K (p+2)) = 0 := by
    funext i
    simp [U,AddCommGroup.sub_self]
  have lz : lift r p b (c+a) (0 : Poly K) = 0 := by
    have e := BinarySplit.lift_add r p b (c+a) (0 : Poly K) 0
    rw [AddCommMonoid.add_zero] at e
    exact (AddCommGroup.add_left_inj _).mp (e.symm.trans (AddCommMonoid.zero_add _).symm)
  rw [basisEncode,ordinary_source]
  by_cases h : l = 3 <;>
    simp [Interpolate.source,BinarySplit.source,collapse,h,embed,uz,lz,
      AddCommMonoid.zero_add,AddCommMonoid.add_zero]

end ThinMatmul.Layer.Split

namespace ThinMatmul.Layer.Split
open Lean.Grind ThinMatmul.PolynomialSplit
open ThinMatmul.BinarySplit (U Q lift corrected)
universe u
variable {K : Type u} [Field K] {p b c r : Nat}

/-- The quotient coordinates must be removed before reading back
the ordinary ones. The uncorrected pull is only a left inverse of U. -/
def basisDecode (r b c : Nat) (g : Rows K (p+1)) : Blocks K p :=
  separate (corrected r b c g) (Q r b c g)

theorem read_binary (l : Fin 4) (x : Interpolate.Local p) (g : Rows K (p+1)) :
    Interpolate.read l x (basisDecode r b c g) =
      BinarySplit.Refinement.readout r b c l x g := by
  rcases Interpolate.four_cases l with rfl|rfl|rfl|rfl <;> rfl

theorem basisDecode_encode (size : (p+1)*r = b+c) {w : Blocks K p} (h : Valid b c w) :
    basisDecode r b c (basisEncode r b c w) = w := by
  have f := ordinary_fits h
  rw [basisEncode,basisDecode,corrected,BinarySplit.Q_add,BinarySplit.Q_U size f,
    BinarySplit.Q_lift _ _ _ h.2.2.2,AddCommMonoid.zero_add,AddCommGroup.add_sub_cancel,
    BinarySplit.pull_U (by omega) f,separated]

theorem basisEncode_decode (size : (p+1)*r = b+c) {g : Rows K (p+1)} (h : Fits (b+r) g) :
    Valid b c (basisDecode r b c g) ∧ basisEncode r b c (basisDecode r b c g) = g := by
  obtain ⟨f,z,hf,hz,hg,_⟩ := BinarySplit.decomposition size h
  have e : basisEncode r b c (separate f z) = g := by
    rw [basisEncode,joined]; exact hg
  have ok := separate_valid hf hz
  rw [← e,basisDecode_encode size ok]
  exact ⟨ok,rfl⟩

end ThinMatmul.Layer.Split
