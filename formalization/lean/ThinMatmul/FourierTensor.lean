import ThinMatmul.FourierCRT

/-!
# Composite orders and independent copies

For a list of coprime orders the product root gives exactly the tensor
product of the transforms in residue coordinates. With one reserved
digit per factor, the two matching rounds implement this transform
independently on every copy and return all spare positions to zero.
-/

namespace ThinMatmul.Fourier
open Lean.Grind ThinMatmul.Panel ThinMatmul.SpareCopies
attribute [local instance] Semiring.natCast
universe u
variable {K : Type u} [CommRing K] {a b p h : Nat}

structure Digit (K : Type u) [CommRing K] where
  n : Nat
  z : K
  pos : 0 < n
  order : z ^ n = 1
  principal : Principal n z
  c : K
  unit : c * (n : K) = 1

def Digit.factor (d : Digit K) : Factor K := Fourier.factor d.principal d.c d.unit

def Root.digit {z : K} (r : Root p a z) (le : b ≤ a) {L : Nat} (d : p^a ∣ L)
    (c : K) (unit : c * (L : K) = 1) : Digit K :=
  ⟨p^b,z ^ (p^a/p^b),Nat.pow_pos (Nat.lt_trans (by decide) r.prime.1),
    r.lower_order le,r.principal le,_,
    unit_divisor (Nat.dvd_trans (Nat.pow_dvd_pow p le) d) c unit⟩

def modulus : List (Digit K) → Nat
  | [] => 1
  | d :: l => d.n * modulus l

def root : List (Digit K) → K
  | [] => 1
  | d :: l => d.z * root l

def compatible : List (Digit K) → Prop
  | [] => True
  | d :: l => Nat.Coprime d.n (modulus l) ∧ compatible l

theorem modulus_pos (l : List (Digit K)) : 0 < modulus l := by
  induction l with
  | nil => exact Nat.zero_lt_one
  | cons d l ih => exact Nat.mul_pos d.pos ih

theorem root_order (l : List (Digit K)) : root l ^ modulus l = 1 := by
  induction l with
  | nil => exact Semiring.one_pow _
  | cons d l ih => exact prod_order d.order ih

abbrev factors (l : List (Digit K)) := l.map Digit.factor

def encode : (l : List (Digit K)) → Fin (modulus l) → coords (factors l)
  | [], _ => ()
  | d :: l, i =>
    let j := residues d.pos (modulus_pos l) i
    (j.1,encode l j.2)

theorem encode_inj (l : List (Digit K)) (ok : compatible l) :
    Function.Injective (encode l) := by
  induction l with
  | nil =>
    intro i j _
    change Fin 1 at i j
    apply Fin.ext
    omega
  | cons d l ih =>
    intro i j he
    let r := residues d.pos (modulus_pos l)
    change ((r i).1,encode l (r i).2) = ((r j).1,encode l (r j).2) at he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    exact residues_inj d.pos (modulus_pos l) ok.1 (Prod.ext h₁ (ih ok.2 h₂))

theorem encode_onto (l : List (Digit K)) (ok : compatible l)
    (x : coords (factors l)) : ∃ i, encode l i = x := by
  induction l with
  | nil => exact ⟨⟨0,Nat.zero_lt_one⟩,rfl⟩
  | cons d l ih =>
    change Fin d.n × coords (factors l) at x
    obtain ⟨j,hj⟩ := ih ok.2 x.2
    obtain ⟨i,hi⟩ := residues_onto d.pos (modulus_pos l) ok.1 (x.1,j)
    refine ⟨i,?_⟩
    change ((residues d.pos (modulus_pos l) i).1,
      encode l (residues d.pos (modulus_pos l) i).2) = x
    rw [hi]
    exact Prod.ext rfl hj

theorem composite (l : List (Digit K)) (ok : compatible l)
    (x : coords (factors l) → K) (i : Fin (modulus l)) :
    F (root l) (x ∘ encode l) i = tensor (factors l) x (encode l i) := by
  induction l with
  | nil =>
    change F 1 (fun _ : Fin 1 => x ()) i = x ()
    simp [F,entry,List.finRange_succ,Semiring.one_pow,Semiring.one_mul,
      AddCommMonoid.add_zero]
  | cons d l ih =>
    let r := residues d.pos (modulus_pos l) i
    let input := fun y : Fin d.n × Fin (modulus l) => x (y.1,encode l y.2)
    refine Eq.trans (crt d.pos _ ok.1 d.order (root_order l) input i) ?_
    change F d.z (fun u => F (root l) ((fun y => x (u,y)) ∘ encode l) r.2) r.1 =
      F d.z (fun u => tensor (factors l) (fun y => x (u,y)) (encode l r.2)) r.1
    simp only [ih ok.2]

theorem copies (l : List (Digit K)) (ok : compatible l)
    (v : Vec K (cells h (factors l))) :
    let t := factors l
    let y := layers h 1 t (axes (padding h) t v)
    (∀ j i, readCopy (h+1) t (widen h (digits t) j) y (encode l i) =
      F (root l) (readCopy h t j v ∘ encode l) i) ∧
    (∀ j, spare h (digits t) j → readCopy (h+1) t j y = (fun _ => 0)) := by
  have he := independent_copies (factors l) v
  exact ⟨fun j i => (congrFun (he.1 j) (encode l i)).trans
    (composite l ok (readCopy h _ j v) i).symm,he.2⟩

end ThinMatmul.Fourier
