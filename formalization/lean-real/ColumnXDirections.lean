import ColumnXCode

/-! Arbitrary packed orders in every column. The second group of
columns reverses the input coordinate and contributes the scalar
normalization. The other two use forward transforms. -/
namespace ThinMatmul.IntegralAlgebra.ColumnX
open Initial (radius reserve width)
open SpareCopies
open Population (ell)
open SingleRun.Spare (reserved)
open IntegralLayers (exponent raw)
open WindowPower (budget)
open PackedFourier.X (join join_onto)
section
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m n D N b k : ℕ} {hm : 0 < m} {B S T : Type}

open PackedRestriction (Dimensions Eval Row Wire Slot)
open PackedFourier (Table forward backward)
open BodyColumns (Ready hit)
open BodyColumns.Ready (valid Room)
variable {U : Type} {ok : U → Prop} {C c d : ℕ}
  {P A L : Dimensions} {q : Table (K hm) P d}

structure Supply (hm : 0 < m) (n : ℕ) (P : Dimensions) (d : ℕ) (q : Table (K hm) P d) where
  divides : ∀ a i, i < d → P a i ∣ m
  sizes : ∀ p : Part m, p.size ≤ width n
  root : ∀ a i (hi : i < d) (hp : 0 < P a i), q.root a i =
    Fourier.root (digits hm hp (divides a i hi))

def charge (P : Dimensions) (a : Fin 3) (d : ℕ) :=
  ((List.range d).map (fun i => (P a i).primeFactors.card)).sum

theorem charge_succ (P : Dimensions) (a : Fin 3) (d : ℕ) :
    charge P a (d+1) = charge P a d + (P a d).primeFactors.card := by
  simp [charge,List.range_succ]

def factors (P : Dimensions) (d : ℕ) := charge P 0 d + (charge P 1 d + charge P 2 d)

namespace Supply
variable (s : Supply hm n P d q) (r : Ready hm C c P d q)
    (a : Fin 3) (x : U → Row) (fits : ∀ i, ok i → ∀ j < d, (x i j).toNat < P a j)
    (k : ℕ) (h : k < d)

def digitsAt := digits hm (r.pos a k h) (s.divides a k h)

theorem good : Good n (Fourier.factors (s.digitsAt r a k h)) := by
  intro z hz
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
  obtain ⟨p,rfl⟩ := ((digits_spec hm (r.pos a k h) (s.divides a k h)).2.2.2 u hu).2
  exact ⟨p,s.sizes p,rfl⟩

def residues : Fin (P a k) ≃ coords (Fourier.factors (s.digitsAt r a k h)) :=
  let info := digits_spec hm (r.pos a k h) (s.divides a k h)
  crt _ info.1 info.2.1

theorem entry (i j : Fin (P a k)) :
    tensor (Fourier.factors (s.digitsAt r a k h)) (hit (s.residues r a k h i))
      (s.residues r a k h j) = Fourier.entry (q.root a k) j i := by
  rw [s.root a k h (r.pos a k h)]
  exact crt_at _ (digits_spec _ _ _).1 (digits_spec _ _ _).2.1 _ _

def direct : Code hm n 0 (P a k).primeFactors.card ok (r.readOne a x fits k h).place
    (fun i j => forward (q.root a k) (x i k).toNat j) where
  fs := Fourier.factors (s.digitsAt r a k h)
  tests := .base _
  good := s.good r a k h
  len := by rw [Fourier.factors,List.length_map];exact (digits_spec hm (r.pos a k h) (s.divides a k h)).2.2.1
  source := s.residues r a k h
  target := s.residues r a k h
  scalar := IntegralLayers.Coeff.idle _ _ _
  value := (Code.unit hm n ok).value
  exact_at := by
    intro i hi j
    rw [s.entry]
    change (1:K hm) * ((q.root a k)^(j.val*((x i k).toNat % P a k))) = _
    rw [Lean.Grind.Semiring.one_mul,Nat.mod_eq_of_lt (fits _ hi _ h)]
    rfl

def inverse : Code hm n 1 (P a k).primeFactors.card ok (r.inverseOne a x fits k h).place
    (fun i j => backward (q.root a k) (q.inv a k) (x i k).toNat j) where
  fs := Fourier.factors (s.digitsAt r a k h)
  tests := .base _
  good := s.good r a k h
  len := by rw [Fourier.factors,List.length_map];exact (digits_spec hm (r.pos a k h) (s.divides a k h)).2.2.1
  source := (flip _).trans (s.residues r a k h)
  target := s.residues r a k h
  scalar := BodyColumns.inv hm (P a k)
  value := ⟨m/P a k,by rw [pow_one];exact Nat.div_le_self ..,rfl⟩
  exact_at := by
    intro i hi j
    let z := (r.inverseOne a x fits k h).place i
    have ze : z = ⟨(x i k).toNat,fits _ hi _ h⟩ := Fin.ext (Nat.mod_eq_of_lt (fits _ hi _ h))
    change _ * tensor _ (hit (s.residues r a k h (Fourier.J z))) _ = _
    rw [s.entry,ze,backward,dite_eq_left (fits _ hi _ h),r.inv a k h]
    simp only [Fourier.entry,mul_comm j.val]

def read (w : ℕ) (hw : w ≤ d) :
    Code hm n 0 (charge P a w) ok (r.readCols a x fits w hw).place
      (fun i (j : Eval (P a) w) => q.read a (x i) j) := by
  match w with
  | 0 => exact Code.unit hm n ok
  | w+1 =>
    rw [charge_succ]
    exact (read w (Nat.le_of_succ_le hw)).times (s.direct r a x fits w hw)

def recover (w : ℕ) (hw : w ≤ d) :
    Code hm n w (charge P a w) ok (r.inverseCols a x fits w hw).place
      (fun i (j : Eval (P a) w) => q.recover a (x i) j) := by
  match w with
  | 0 => exact Code.unit hm n ok
  | w+1 =>
    rw [charge_succ]
    exact (recover w (Nat.le_of_succ_le hw)).times (s.inverse r a x fits w hw)

def left (room : Room A L P d) :
    Code hm n d (factors P d) (valid d A L 0) (r.X room).place q.atX := by
  have a := s.read r 0 Prod.fst (room.first 0) d le_rfl
  have b := s.recover r 1 (fun x : PackedRestriction.Slot => x.2.2) (room.third 0) d le_rfl
  have c := s.read r 2 (fun x : PackedRestriction.Slot => x.2.1) (room.second 0) d le_rfl
  have u := a.times (b.times c)
  rw [Nat.add_zero,Nat.zero_add] at u
  apply u.revalue
  intro i _ j
  simp only [Table.atX]
  grind

end Supply

end
end ThinMatmul.IntegralAlgebra.ColumnX

