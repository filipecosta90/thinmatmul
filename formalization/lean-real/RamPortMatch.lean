import RamPortBasis
import RegSketch

/-! Compare original algebra registers directly on the selected
constructor path. Both children of a product are charged, while a sum
only consults its occupied summand. Finite ordinals are serialized
and compared on actual bit lists. -/
namespace ThinMatmul.WireNames.Shape
open WordRAM.Flat
variable {R : Type}

def bump (v : Bool × ℕ) := (v.1,v.2+8)
def compare : {R : Type} → Shape R → R → R → Bool × ℕ
  | _,.unit,_,_ => (true,4)
  | _,.ord n,x,y => (Freeze.Test.encoded (Physical.Port.fin n)).compare x y
  | _,.bool,x,y => (decide (x=y),4)
  | _,.plus a _,.inl x,.inl y => bump (a.compare x y)
  | _,.plus _ b,.inr x,.inr y => bump (b.compare x y)
  | _,.plus _ _,.inl _,.inr _ => (false,4)
  | _,.plus _ _,.inr _,.inl _ => (false,4)
  | _,.pair a b,(x,y),(z,w) =>
    let u := a.compare x z
    let v := b.compare y w
    (u.1 && v.1,u.2+v.2+8)

theorem compare_eq (s : Shape R) (x y : R) : (s.compare x y).1 = true ↔ x=y := by
  induction s with
  | unit => simp [compare]
  | bool => simp [compare]
  | ord n => exact (Freeze.Test.encoded (Physical.Port.fin n)).correct x y
  | plus a b ha hb => cases x <;> cases y <;> simp [compare,bump,ha,hb]
  | pair a b ha hb =>
    obtain ⟨x,i⟩ := x
    obtain ⟨y,j⟩ := y
    simp [compare,ha,hb]

theorem compare_le (s : Shape R) {B : ℕ} (h : s.range ≤ B) (x y : R) :
    (s.compare x y).2 ≤ 80*(B+1)*s.depth+4 := by
  induction s with
  | unit => simp [compare,depth]
  | bool => simp [compare,depth]
  | ord n =>
    have v := Freeze.Test.encoded_fits (Physical.Port.fin n) [y] x y List.mem_cons_self
    change n ≤ B at h
    simp only [Freeze.Test.allowance,Physical.Port.fin] at v
    exact v.trans (by rw [depth];omega)
  | plus a b ha hb =>
    simp only [range,max_le_iff] at h
    have u := Nat.mul_le_mul_left (80*(B+1)) (le_max_left a.depth b.depth)
    have v := Nat.mul_le_mul_left (80*(B+1)) (le_max_right a.depth b.depth)
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        have := ha h.2.1 x y
        simp only [compare,bump,depth,mul_add (80*(B+1)),mul_one]
        omega
      | inr => simp [compare]
    | inr x =>
      cases y with
      | inl => simp [compare]
      | inr y =>
        have := hb h.2.2 x y
        simp only [compare,bump,depth,mul_add (80*(B+1)),mul_one]
        omega
  | pair a b ha hb =>
    obtain ⟨x,i⟩ := x
    obtain ⟨y,j⟩ := y
    rw [range,max_le_iff] at h
    have := ha h.1 x y
    have := hb h.2 i j
    simp only [compare,depth,mul_add (80*(B+1)),mul_one]
    omega
end ThinMatmul.WireNames.Shape

namespace ThinMatmul.WordRAM.Flat.Registers
open WireNames
variable {R : Type} {q B t : ℕ}

structure Match (R : Type) (q : ℕ) where
  test : R → R → Bool × ℕ
  eq : ∀ x y, (test x y).1 = true ↔ x=y
  bound : ∀ x y, (test x y).2 ≤ q

def typed (u : WireNames.Labels B t R) : Match R (80*(B+1)*t+4) where
  test := u.form.compare
  eq := u.form.compare_eq
  bound x y := (u.form.compare_le u.small x y).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ u.short) _)

end ThinMatmul.WordRAM.Flat.Registers
