import ThinMatmul.LayerBasis
import ThinMatmul.LayerSplitBasis

/-!
# Square split bases

Both sides of the two-block split have (p+1)(b+r) coefficients.
Use that exact order for each matrix, with no doubling of the
alphabet to turn a general rectangular map into a shear.
-/
namespace ThinMatmul.Layer.Split
open Lean.Grind ThinMatmul.PolynomialSplit ThinMatmul.BatchRestriction
open ThinMatmul.SpareCopies (Linear Iso plus)
universe u
variable {K : Type u} [Field K] {p b c r n : Nat}

abbrev Index (p b c : Nat) := (Fin p × Fin b) ⊕ Fin b ⊕ Fin b ⊕ Fin c

def number (size : (p+1)*r = b+c) : Numbering (Index p b c) ((p+1)*(b+r)) :=
  ((Numbering.pair p b).sum ((Numbering.single b).sum
    ((Numbering.single b).sum (Numbering.single c)))).cast (by
       rw [Nat.mul_add (p+1),size,Nat.succ_mul]; omega)

def extend (f : Fin n → K) : Poly K := fun j => if h : j < n then f ⟨j,h⟩ else 0

theorem short_extend (f : Fin n → K) : Short n (extend f) :=
  fun j h => by simp [extend, Nat.not_lt.mpr h]

theorem extend_back {f : Poly K} (hf : Short n f) :
    extend (fun i : Fin n => f i.val) = f := by
  funext j
  unfold extend
  split
  · rfl
  · exact (hf _ (by omega)).symm

def fill (f : Index p b c → K) : Blocks K p where
  pairs i := extend (fun j => f (.inl (i,j)))
  x := extend (fun j => f (.inr (.inl j)))
  y := extend (fun j => f (.inr (.inr (.inl j))))
  z := extend (fun j => f (.inr (.inr (.inr j))))

def choose (w : Blocks K p) : Index p b c → K
  | .inl (i,j) => w.pairs i j.val
  | .inr (.inl j) => w.x j.val
  | .inr (.inr (.inl j)) => w.y j.val
  | .inr (.inr (.inr j)) => w.z j.val

theorem fill_valid (f : Index p b c → K) : Valid b c (fill f) := by
  simp only [Valid,fill,PolynomialSplit.Fits,short_extend,implies_true,and_self]

theorem recover (f : Index p b c → K) : choose (fill f) = f := by
  funext i
  rcases i with i|i|i|i <;> simp [choose,fill,extend]

theorem refill {w : Blocks K p} (hw : Valid b c w) : fill (choose (b := b) (c := c) w) = w := by
  unfold fill
  simp only [choose,extend_back hw.2.1,extend_back hw.2.2.1,extend_back hw.2.2.2,
    extend_back (hw.1 _)]

def rows (f : Cell p n → K) : Rows K (p+1) := fun i => extend (fun j => f (i,j))

def takeRows (v : Rows K (p+1)) (i : Cell p n) := v i.1 i.2.val

theorem rows_fit (f : Cell p n → K) : PolynomialSplit.Fits n (rows f) := fun i => short_extend (fun j => f (i,j))

theorem rows_back {w : Rows K (p+1)} (hw : PolynomialSplit.Fits n w) : rows (takeRows (n := n) w) = w :=
  funext fun i => extend_back (hw i)

theorem take_back (f : Cell p n → K) : takeRows (rows f) = f := by
  funext i
  simp [takeRows,rows,extend]

variable (size : (p+1)*r = b+c)
abbrev degree (p b r : Nat) := (p+1)*(b+r)

def encodeVec (f : Fin (degree p b r) → K) : Fin (degree p b r) → K :=
  takeRows (basisEncode r b c (fill (f ∘ (number size).idx))) ∘ (Numbering.pair _ _).elt

def decodeVec (f : Fin (degree p b r) → K) : Fin (degree p b r) → K :=
  choose (basisDecode r b c (rows (f ∘ (Numbering.pair _ _).idx))) ∘ (number size).elt

theorem enc_dec (f : Fin (degree p b r) → K) : encodeVec size (decodeVec size f) = f := by
  let v : Cell p (b+r) → K := f ∘ (Numbering.pair _ _).idx
  have read : decodeVec size f ∘ (number size).idx = choose (basisDecode r b c (rows v)) := by
    funext i
    simp [decodeVec,v,Numbering.read]
  obtain ⟨valid,inv⟩ := basisEncode_decode size (rows_fit v)
  rw [encodeVec,read,refill valid,inv,take_back]
  funext i
  simp [v,Numbering.put]

theorem dec_enc (f : Fin (degree p b r) → K) : decodeVec size (encodeVec size f) = f := by
  let v : Index p b c → K := f ∘ (number size).idx
  have read : encodeVec size f ∘ (Numbering.pair _ _).idx = takeRows (basisEncode r b c (fill v)) := by
    funext i
    simp [encodeVec,v,Numbering.read]
  rw [decodeVec,read,rows_back (fits_basisEncode size (fill_valid v)),
    basisDecode_encode size (fill_valid v),recover]
  funext i
  simp [v,Numbering.put]

def branch : Index p b c → Fin 4
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr (.inl _)) => 2
  | .inr (.inr (.inr _)) => 3

def localIndex (hp : 0 < p) : Index p b c → Interpolate.Local p
  | .inl (i,j) => (i,j.val)
  | .inr (.inl j) => (⟨0,hp⟩,j.val)
  | .inr (.inr (.inl j)) => (⟨0,hp⟩,j.val)
  | .inr (.inr (.inr j)) => (⟨0,hp⟩,j.val)

omit [Field K] in
theorem chosen (hp : 0 < p) (z : Index p b c) (w : Blocks K p) :
    choose w z = Interpolate.read (branch z) (localIndex hp z) w := by
  rcases z with z|z|z|z <;> rfl

theorem decode_linear (hp : 0 < p) : Linear (decodeVec (K := K) size) := by
  let e := Numbering.pair (p+1) (b+r)
  let load := fun f : Fin (degree p b r) → K => rows (f ∘ e.idx)
  have add (x y) : load (plus x y) = load x + load y := by
    funext i j
    simp only [load,rows,extend,plus,Function.comp_apply,add_at]
    split <;> simp [Semiring.add_zero]
  have mul (a x) : load (SpareCopies.scale a x) = scaleRows a (load x) := by
    funext i j
    simp only [load,rows,extend,scaleRows,scale,SpareCopies.scale,Function.comp_apply]
    split <;> simp [Semiring.mul_zero]
  have read (x : Fin (degree p b r) → K) (j : Fin (degree p b r)) :
      decodeVec size x j = BinarySplit.Refinement.readout r b c (branch ((number size).elt j))
        (localIndex hp ((number size).elt j)) (load x) :=
    (chosen hp _ _).trans (read_binary _ _ _)
  constructor
  · intro x y
    funext i
    rw [read,add]
    rw [BinarySplit.Refinement.readout_add,plus,read,read]
  · intro a x
    funext i
    rw [read,mul]
    rw [BinarySplit.Refinement.readout_scale,SpareCopies.scale,read]

def iso (hp : 0 < p) : Iso K (Fin (degree p b r)) :=
  ⟨encodeVec size,decodeVec size,
    Power.inverse_linear (decode_linear size hp) (enc_dec size) (dec_enc size),
    decode_linear size hp,enc_dec size,dec_enc size⟩

def square (hp : 0 < p) : Power.Square K (degree p b r) := Power.ofIso (iso size hp)

end ThinMatmul.Layer.Split
