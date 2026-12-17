import OrderDigits
import IntegralShortList
import ThinMatmul.IntegralLayersFourier
import ThinMatmul.IntegralLayersTotal
import Mathlib.RingTheory.Localization.Basic

/-!
# Integral simultaneous Fourier algebra

We use a tower of monic cyclotomic quotients. The explicit free
coordinates detect equality before localization and project an
embedded integer back to itself. Inverting the common modulus
therefore introduces no further relations in the integral algebra.
-/
namespace ThinMatmul.IntegralAlgebra
open SmoothOrders IntegralLayers

def tower (M : ℕ) := Fourier.Algebra.make ℤ (orders M)
abbrev E (M : ℕ) := (tower M).E

noncomputable section

/-- Reuse the operations of the core coefficient ring in Mathlib's
localization. This is deliberately a local construction. -/
@[instance_reducible] private def compatible (R : Type) [Lean.Grind.CommRing R] : CommRing R where
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  neg := Neg.neg
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc := Lean.Grind.Semiring.add_assoc
  add_comm := Lean.Grind.Semiring.add_comm
  add_zero := Lean.Grind.Semiring.add_zero
  zero_add := fun x => (Lean.Grind.Semiring.add_comm _ x).trans (Lean.Grind.Semiring.add_zero x)
  sub_eq_add_neg := Lean.Grind.Ring.sub_eq_add_neg
  mul_assoc := Lean.Grind.Semiring.mul_assoc
  mul_comm := Lean.Grind.CommSemiring.mul_comm
  mul_one := Lean.Grind.Semiring.mul_one
  one_mul := Lean.Grind.Semiring.one_mul
  zero_mul := Lean.Grind.Semiring.zero_mul
  mul_zero := Lean.Grind.Semiring.mul_zero
  left_distrib := Lean.Grind.Semiring.left_distrib
  right_distrib := Lean.Grind.Semiring.right_distrib
  neg_add_cancel := Lean.Grind.Ring.neg_add_cancel

variable {R : Type} [Lean.Grind.CommRing R] {a M : ℕ}

/-- An injective coefficient map that makes a chosen element invertible. -/
structure Extension (R : Type) [Lean.Grind.CommRing R] (x : R) where
  K : Type
  [ring : Lean.Grind.CommRing K]
  h : Copies.Hom R K
  inj : Function.Injective h.map
  c : K
  unit : c * h.map x = 1

attribute [instance] Extension.ring

def localize (x : R) (regular : ∀ u v : R, x*u = x*v → u = v) : Extension R x := by
  letI : CommRing R := compatible R
  let S := Submonoid.powers x
  let K := Localization S
  let f := algebraMap R K
  let y : S := ⟨x,Submonoid.mem_powers x⟩
  have unit : Localization.mk (1:R) y * f x = 1 := by
    change Localization.mk (1:R) y * algebraMap R (Localization S) x = 1
    rw [← Localization.mk_one_eq_algebraMap,Localization.mk_mul,one_mul,mul_one]
    exact Localization.mk_self y
  refine ⟨K,⟨f,map_one f,map_add f,map_mul f⟩,?_,Localization.mk 1 y,unit⟩
  intro u v eq
  obtain ⟨⟨t,mem⟩,h⟩ := (IsLocalization.eq_iff_exists S K).mp eq
  obtain ⟨n,rfl⟩ := (Submonoid.mem_powers_iff t x).mp mem
  change x^n * u = x^n * v at h
  clear eq mem
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ',mul_assoc,mul_assoc] at h
    exact ih (regular _ _ h)

/-- Every entry of a finite rank decomposition in this localization
has denominator a power of the inverted scalar. -/
theorem numerator (x : R) (reg : ∀ u v : R, x*u = x*v → u = v)
    (z : (localize x reg).K) :
    ∃ (k : ℕ) (a : R), z * (localize x reg).h.map (x^k) = (localize x reg).h.map a := by
  let power := fun k : ℕ => x^k
  let _ : CommRing R := compatible R
  let S := Submonoid.powers x
  change Localization S at z
  obtain ⟨⟨a,⟨t,mem⟩⟩,eq⟩ := IsLocalization.surj S z
  obtain ⟨k,rfl⟩ := (Submonoid.mem_powers_iff t x).mp mem
  have same (i : ℕ) : power i = x^i := by
    induction i with
    | zero => exact (Lean.Grind.Semiring.pow_zero x).trans (pow_zero x).symm
    | succ i h => exact (Lean.Grind.Semiring.pow_succ x i).trans (by rw [pow_succ,← h])
  refine ⟨k,a,?_⟩
  change z * algebraMap R (Localization S) (x^k) = algebraMap R (Localization S) a at eq
  rw [← same] at eq
  exact eq

attribute [local instance] Lean.Grind.Semiring.natCast

/-- Integer scalars act regularly even though no domain instance
is assumed for the algebra. -/
theorem regular (D : Copies.Coordinates ℤ R a) (hm : 0 < M) (u v : R)
    (eq : (M:R) * u = (M:R) * v) : u = v := by
  rw [Lean.Grind.CommSemiring.mul_comm _ u,Lean.Grind.CommSemiring.mul_comm _ v,
    ← D.embed_nat] at eq
  apply D.ext
  intro i
  have h := congrArg (D.coord i) eq
  rw [D.linear,D.linear] at h
  exact mul_right_cancel₀ (show (M:ℤ) ≠ 0 by omega) h


theorem rank_bound (hm : 0 < M) : Fourier.rank (orders M) ≤ M :=
  (Fourier.rank_le _).trans_eq (common_eq hm)

def extension (hm : 0 < M) : Extension (E M) (M : E M) :=
  localize _ (regular (tower M).D hm)

abbrev K (hm : 0 < M) := (extension hm).K

theorem unit (hm : 0 < M) : (extension hm).c * (M : K hm) = 1 := by
  simpa only [FourierPower.cast] using (extension hm).unit

abbrev Part (M : ℕ) := Fourier.Part (orders M)

def root (p : Part M) : E M :=
  (tower M).z p.q p.chosen ^ (p.q.size / p.size)

theorem principal (p : Part M) : Fourier.Principal p.size (root p) :=
  ((tower M).roots p.q p.chosen).principal p.le

theorem divides (hm : 0 < M) (p : Part M) : p.size ∣ M :=
  (Nat.pow_dvd_pow p.q.p p.le).trans ((Fourier.order_dvd p.q p.chosen).trans
    (dvd_of_eq (common_eq hm)))

def matrix (hm : 0 < M) (p : Part M) :=
  FourierPower.matrix (extension hm).h (principal p) (divides hm p) (unit hm)

def lift (hm : 0 < M) (p : Part M) :
    Lift (extension hm).h (M : E M) (matrix hm p) :=
  FourierPower.lift (extension hm).h (principal p) (divides hm p) (unit hm)

theorem clear (hm : 0 < M) (p : Part M) {m H : ℕ}
    (neg : Bool) (le : m ≤ H) (i j : Fin p.size) :
    (extension hm).h.map (((lift hm p).entry neg le i j).cleared) =
      (M : K hm)^H * (if neg then ((matrix hm p).power m).g
        else ((matrix hm p).power m).f) (Layer.delta j) i :=
  FourierPower.clear (extension hm).h (principal p) (divides hm p) (unit hm) neg le i j


/-- One digit of the actual transform, with precisely the inverse used
in the integral lift above. -/
def digit (hm : 0 < M) (p : Part M) : Fourier.Digit (K hm) where
  n := p.size
  z := (extension hm).h.map (root p)
  pos := Nat.pow_pos p.q.prime_pos
  order := by
    rw [← IntegralLayers.map_pow]
    have eq : root p ^ p.size = 1 := ((tower M).roots p.q p.chosen).lower_order p.le
    rw [eq,(extension hm).h.one]
  principal := FourierPower.principal _ (principal p)
  c := (extension hm).c * ((M/p.size : ℕ) : K hm)
  unit := Fourier.unit_divisor (divides hm p) _ (unit hm)

theorem digit_matrix (hm : 0 < M) (p : Part M) :
    (digit hm p).factor.A = matrix hm p := rfl

theorem modulus (hm : 0 < M) (s : List (Part M)) :
    Fourier.modulus (s.map (digit hm)) = (s.map Fourier.Part.size).prod := by
  induction s with
  | nil => rfl
  | cons i s ih => exact congrArg (i.size * ·) ih

theorem coprime (hm : 0 < M) (s : List (Part M)) (ok : Fourier.Distinct s) :
    Fourier.compatible (s.map (digit hm)) := by
  induction s with
  | nil => exact True.intro
  | cons i s ih =>
    have ne := Fourier.coprime_rest i s (List.pairwise_cons.mp ok).1
    rw [← modulus hm] at ne
    exact ⟨ne,ih (List.pairwise_cons.mp ok).2⟩

variable {w : ℕ}

def digits (hm : 0 < M) (hw : 0 < w) (dv : w ∣ M) :=
  (shortParts hm hw dv).map (digit hm)

theorem digits_spec (hm : 0 < M) (hw : 0 < w) (dv : w ∣ M) :
    Fourier.compatible (digits hm hw dv) ∧ Fourier.modulus (digits hm hw dv) = w ∧
    (digits hm hw dv).length = w.primeFactors.card ∧
    ∀ t ∈ digits hm hw dv, 1 < t.n ∧ ∃ p : Part M, t = digit hm p := by
  obtain ⟨ok,eq,len,nontrivial⟩ := shortParts_spec hm hw dv
  refine ⟨coprime hm _ ok,(modulus hm _).trans eq,by rw [digits,List.length_map,len],?_⟩
  intro t ht
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
  exact ⟨nontrivial p hp,p,rfl⟩

open SpareCopies in
theorem run (hm : 0 < M) (hw : 0 < w) (dv : w ∣ M) {h : ℕ}
    (v : Vec (K hm) (cells h (Fourier.factors (digits hm hw dv)))) :
    let ds := digits hm hw dv
    let t := Fourier.factors ds
    let y := layers h 1 t (axes (padding h) t v)
    (∀ j i, readCopy (h+1) t (widen h (SpareCopies.digits t) j) y (Fourier.encode ds i) =
      Fourier.F (Fourier.root ds) (readCopy h t j v ∘ Fourier.encode ds) i) ∧
    (∀ j, spare h (SpareCopies.digits t) j → readCopy (h+1) t j y = (fun _ => 0)) :=
  Fourier.copies _ (digits_spec hm hw dv).1 v


open IntegralList Layer
variable {T : MultiTensor.Tensor ℤ} [DecidableEq T.X] {r e N : ℕ}

def package (hm : 0 < M) (F : ListForm (E M) T r e)
    (ok : F.multiple (tower M).D.embed ((M^N : ℕ):ℤ)) : Cleared T M where
  algebra := E M
  ring := (tower M).ring
  dim := Fourier.rank (orders M)
  fits := rank_bound hm
  basis := (tower M).D
  products := r
  extra := e
  exponent := N
  list := F
  correct := ok

variable {S U V : Type} {P Q B : ℕ}

abbrev StepList (hm : 0 < M) (S : Type) (P : ℕ) :=
  List (Factor (extension hm).h (M : E M) S P)

/-- Compare a raw contraction with the integer coefficient and
then descend all three legs at once. -/
theorem contract (hm : 0 < M)
    (X : StepList hm S P) (Y : StepList hm U Q) (Z : StepList hm V B)
    (ls : List (S × U × V)) (x : S → E M) (y : U → E M) (z : V → E M)
    (n : ℤ) (valid :
      contraction ls (Layer.run (raw X) ((extension hm).h.map ∘ x))
        (Layer.run (raw Y) ((extension hm).h.map ∘ y))
        (Layer.run (raw Z) ((extension hm).h.map ∘ z)) =
        (extension hm).h.map ((tower M).D.embed n)) :
    contraction ls (Layer.run (cleared X) x) (Layer.run (cleared Y) y) (Layer.run (cleared Z) z) =
      (tower M).D.embed (((M ^ total X Y Z : ℕ) : ℤ)*n) := by
  rw [descend X Y Z (extension hm).inj _ _ _ _ _ valid,(tower M).D.mul,
    Nat.cast_pow,(tower M).D.embed_pow,(tower M).D.embed_nat]

/-- Only the raw coefficient identity and the extraction of a short list
from the cleared layers remain network-specific. -/
def assemble (hm : 0 < M) (F : ListForm (E M) T r e)
    (X : StepList hm S P) (Y : StepList hm U Q) (Z : StepList hm V B)
    (ls : List (S × U × V))
    (x : T.X → S → E M) (y : T.Y → U → E M) (z : T.Z → V → E M)
    (valid : ∀ i ∈ T.xs, ∀ j ∈ T.ys, ∀ k ∈ T.zs,
      contraction ls (Layer.run (raw X) ((extension hm).h.map ∘ x i))
        (Layer.run (raw Y) ((extension hm).h.map ∘ y j))
        (Layer.run (raw Z) ((extension hm).h.map ∘ z k)) =
        (extension hm).h.map ((tower M).D.embed (T.coeff i j k)))
    (extract : ∀ i ∈ T.xs, ∀ j ∈ T.ys, ∀ k ∈ T.zs, F.coeff i j k =
      contraction ls (Layer.run (cleared X) (x i)) (Layer.run (cleared Y) (y j)) (Layer.run (cleared Z) (z k))) :
    Cleared T M :=
  package (N := total X Y Z) hm F fun i hi j hj k hk =>
    (extract i hi j hj k hk).trans
      (contract hm X Y Z ls (x i) (y j) (z k) _ (valid i hi j hj k hk))

end
end ThinMatmul.IntegralAlgebra
