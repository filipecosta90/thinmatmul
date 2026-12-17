import FixedResidue

/-! Binary scales on the input matrices add at the output. The
interpretation in ℂ includes purely real inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4200
namespace ThinMatmul.WordRAM.Fixed
open PackedRam (width lanes rowOrder times matrix)
open PackedRam.Integer (bits bits_bound room recover magnitude center map_rows)
open Straight (Grid)
open Signed (coeff encodeInt)
variable {n m d e f a b c v H C h k W L D t : ℕ}

noncomputable def value (s : ℕ) (z : Pair) : ℂ :=
  ((z.1:ℂ) + (z.2:ℂ)*Complex.I) / 2^s

theorem precision (x : Array2 d e) (y : Array2 e f) (u v : ℕ) (o : Grid d f) :
    value (u+v) (dot x y o) =
      matrix (times ℂ) (value u ∘ x) (value v ∘ y) o := by
  let num := fun (r s : Pair → ℤ) (j : Fin e) => r (x (o.1,j)) * s (y (j,o.2))
  let term := fun j : Fin e => value u (x (o.1,j)) * value v (y (j,o.2))
  have claim (l : List (Fin e)) :
      value (u+v) ((l.map (num Prod.fst Prod.fst)).sum - (l.map (num Prod.snd Prod.snd)).sum,
        (l.map (num Prod.fst Prod.snd)).sum + (l.map (num Prod.snd Prod.fst)).sum) =
        (l.map term).sum := by
    induction l with
    | nil => simp [value]
    | cons j l ih =>
      rw [List.map_cons,List.map_cons,List.map_cons,List.map_cons,List.map_cons]
      simp only [List.sum_cons,← ih]
      simp only [value,term,num,Int.cast_add,Int.cast_sub,Int.cast_mul,pow_add]
      field_simp
      ring_nf
      simp only [Complex.I_sq]
      ring
  exact claim (List.finRange e)

def Computes (d e f H : ℕ) (F : Run) :=
  ∀ (x : Array2 d e) (y : Array2 e f), Bounded H x → Bounded H y →
    ∀ u v : ℕ, (multiply F e H (rowOrder x) (rowOrder y)).map (value (u+v)) =
      rowOrder (matrix (times ℂ) (value u ∘ x) (value v ∘ y))

theorem exact_product {F : Run} (hF : Scalar d e f H F) : Computes d e f H F := by
  intro x y hx hy u v
  rw [combine hF x y hx hy,map_rows]
  exact congrArg rowOrder (funext (precision x y u v))

theorem via_modulus {F : Run} {g : ℕ}
    (eval : ∀ (X : Grid d e → ZMod (modulus e H)) (Y : Grid e f → ZMod (modulus e H)),
      let l := Monic.data (legal e H)
      F (binary l g X) (binary l g Y) =
        binary l g (matrix (bi (Signed.timesMod (modulus e H))) X Y))
    (hg : g = 1) : Scalar d e f H F := by
  subst g
  intro x y
  have q := eval (fun i => (x i : ZMod (modulus e H))) (fun i => (y i : ZMod (modulus e H)))
  dsimp only at q
  rw [Signed.encode_data,Signed.encode_data,Signed.residue,Signed.encode_data] at q
  exact q

end ThinMatmul.WordRAM.Fixed
