import RamFlatPanel

/-! The multiplication labels of every replayed stage are explicitly
at most four integer fields. Constructors below use projections only. -/
namespace ThinMatmul.WordRAM.Flat
open Straight Panel
open FiniteFormula (grid)
set_option exponentiation.threshold 262144

structure Labels {W : Type} (s : Schedule W) (d : ℕ) where
  label : W → List ℕ
  length : ∀ w, (label w).length = d
  bound : ∀ w j, j ∈ label w → j < s.size
  different : Function.Injective label

namespace Labels

def base (n : ℕ) : Labels (Schedule.fin n) 1 where
  label x := [x.val]
  length _ := rfl
  bound w j h := by simp only [List.mem_singleton] at h;rw [h,Schedule.size_fin];exact w.isLt
  different _ _ h := Fin.ext (by simpa using h)

variable {A B : Type} {s : Schedule A} {t : Schedule B} {a b : ℕ}

theorem size_pos (s : Schedule A) (x : A) : 0 < s.size :=
  List.length_pos_of_mem (s.covers x)

def pair (x : Labels s a) (y : Labels t b) : Labels (s.pair t) (a+b) where
  label w := x.label w.1 ++ y.label w.2
  length w := by rw [List.length_append,x.length,y.length]
  bound w j h := by
    rw [Schedule.size_pair]
    rcases List.mem_append.mp h with h|h
    · exact (x.bound _ _ h).trans_le (Nat.le_mul_of_pos_right _ (size_pos _ w.2))
    · exact (y.bound _ _ h).trans_le (Nat.le_mul_of_pos_left _ (size_pos _ w.1))
  different p q h := by
    obtain ⟨l,r⟩ := List.append_inj h ((x.length _).trans (x.length _).symm)
    exact Prod.ext (x.different l) (y.different r)

def direct (a b c : ℕ) : Labels (Bilinear.directCode a b c).wires 3 :=
  ((base a).pair (base c)).pair (base b)

def tiles {Q s c : ℕ} (a b : ℕ) (B : Batch Q s c) (g : B.Ready) :
    Labels (Bilinear.panelsCode a b B g).wires 2 :=
  (base _).pair (base _)

def narrowDigits (v : ℕ) : ℕ := if v < 4 then 3 else 2

theorem reduceAnd {p q : Prop} {α : Type} (z : p ∧ q) (f : p → q → α) :
    And.casesOn (motive:=fun _ => α) z f = f z.1 z.2 := by cases z;rfl

theorem reduceSub {T : Type} {pred : T → Prop} {α : Type}
    (z : Subtype pred) (f : ∀ x, pred x → α) :
    Subtype.casesOn (motive:=fun _ => α) z f = f z.1 z.2 := by cases z;rfl

def fit {u v t : ℕ} (P : MM u v t) (d : ℕ) := Labels P.wires d

set_option maxHeartbeats 600000 in
def narrowCase {u v t : ℕ} (hu : t^262144 ≤ u) (hv : t^262144 ≤ v) (ht : 0<t) :
    fit (panelCode hu hv ht) (narrowDigits t) := by
  unfold panelCode narrow narrowDigits
  dsimp only
  by_cases h : t<4
  · rw [ite_eq_left h,dite_eq_left h]
    exact direct u v t
  · rw [ite_eq_right h,dite_eq_right h]
    exact tiles u v _ _

end Labels
end ThinMatmul.WordRAM.Flat

namespace ThinMatmul.WordRAM.Flat
open Straight
set_option exponentiation.threshold 262144
variable {a b c d : ℕ}

structure Code (u : Named a b c) where
  fields : ℕ
  room : fields ≤ 4
  names : Labels u.P.wires fields

namespace Code

def plain (a b c : ℕ) : Code (.mk (Bilinear.directCode a b c) inferInstance) :=
  ⟨3,by decide,Labels.direct _ _ _⟩

def step {I x y k r e u v N M : ℕ} (p : Named a b c)
    (L : Frame I x y k r e u v)
    (hi : 0<I) (hx : 0<x) (hk : 0<k) (hu : 0<u) (hv : 0<v)
    (rows : N≤a*x*u) (inner : M≤b*y*v) : Code (applyFrame p L hi hx hk hu hv rows inner) := by
  letI := p.eq
  unfold applyFrame
  split
  · rename_i h
    let T := arrange p.P h hi
    let F := L.plan p.P T hx hk hu hv
    let w := span_spec hu hv
    let J := Labels.narrowCase w.2.1 w.2.2.1 w.1
    exact ⟨1+Labels.narrowDigits (span u v),by unfold Labels.narrowDigits;split <;> decide,
      (Labels.base (F.tasks (span u v)).length).pair J⟩
  · exact plain _ _ _

def unpack {a b c d : ℕ} : (A : Archive a b c d) → Code (replay A)
  | .start _ _ => plain _ _ _
  | .step prev L hi hx hk hu hv rows inner =>
    step (replay prev) L hi hx hk hu hv rows inner

variable {u : Named a b c} (C : Code u)

def compare : DecidableEq u.P.W := fun i j =>
  if h : C.names.label i = C.names.label j then isTrue (C.names.different h)
  else isFalse (fun q => h (congrArg C.names.label q))

def use : Named a b c := ⟨u.P,C.compare⟩

theorem use_ok : C.use = u := same rfl

theorem short : ∀ w, (C.names.label w).length ≤ 4 ∧
    ∀ j ∈ C.names.label w, j < u.P.work := by
  intro w
  rw [C.names.length]
  exact ⟨C.room,fun j hj => (C.names.bound _ _ hj).trans_le
    (by unfold Bilinear.work Bilinear.products;omega)⟩

end Code
end ThinMatmul.WordRAM.Flat
