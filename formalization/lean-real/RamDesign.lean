import RamAccountLast
import StraightScript

/-! A design contains substitution instructions and integer dimensions.
It can crop, tile and transpose those instructions before the backend
erases wire names. No correctness test is required at runtime. -/
namespace ThinMatmul.WordRAM
open Straight
variable {a b c i j k d A B C u v w n : ℕ}

inductive Design : ℕ → ℕ → ℕ → Type 1 where
  | direct (a b c : ℕ) : Design a b c
  | crop {a b c A B C d : ℕ} (s : Script A B C d) (rows : a ≤ A) (inner : b ≤ B)
      (cols : c ≤ C) : Design a b c
  | tile {a b c A B C d u v w : ℕ} (s : Script A B C d)
      (ha : 0 < A) (hc : 0 < C) (rows : a ≤ u*A) (inner : b ≤ v*B)
      (cols : c ≤ w*C) : Design a b c
  | turn {a b c : ℕ} (s : Design a b c) : Design a c b

namespace Design

def cost {a b c : ℕ} : Design a b c → ℕ
  | .direct _ _ _ => 2*(a*c*b)
  | .crop s _ _ _ => s.emit.P.work
  | @tile _ _ _ A _ C _ u v w s _ _ _ _ _ => u*w*v*(s.emit.P.work + A*C)
  | @turn _ _ _ s => a*b + 2*s.cost

def run {a b c : ℕ} : Design a b c → Named a b c
  | .direct _ _ _ => ⟨Bilinear.directCode a b c,inferInstance⟩
  | .crop s i j k => ⟨s.emit.P.cropCode i j k,s.emit.eq⟩
  | @tile _ _ _ _ _ _ _ u v w s ha hc i j k =>
    letI := s.emit.eq
    ⟨s.emit.P.tileCode ha hc i j k,
      inferInstanceAs (DecidableEq ((Bilinear.directCode u v w).W × s.emit.P.W))⟩
  | .turn s =>
    let r := s.run
    letI := r.eq
    ⟨r.P.reorient,r.eq⟩

theorem direct_check (x y z : ℕ) :
    (direct x y z).run.P.Correct ∧ (direct x y z).run.P.work ≤ (direct x y z).cost := by
  obtain ⟨h,p,i,j,k⟩ := Bilinear.directCode_spec x y z
  refine ⟨h,?_⟩
  change (Bilinear.directCode x y z).work ≤ 2*(x*z*y)
  unfold Bilinear.work
  omega

theorem checked (s : Design a b c) :
    s.run.P.Correct ∧ s.run.P.work ≤ s.cost := by
  induction s with
  | direct => exact direct_check ..
  | crop s i j k =>
    obtain ⟨h,_,work⟩ := s.emit.P.cropCode_spec s.emit.ok i j k
    exact ⟨h,work.le⟩
  | tile s ha hc i j k =>
    obtain ⟨h,_,work⟩ := s.emit.P.tileCode_spec s.emit.ok ha hc i j k
    exact ⟨h,work.le⟩
  | turn s ih =>
    let _ := s.run.eq
    obtain ⟨h,_,work⟩ := s.run.P.reorient_spec ih.1
    exact ⟨h,work.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ ih.2) _)⟩

def middle (s : Script A C B d) (rows : a ≤ A) (inner : b ≤ B) (cols : c ≤ C) :
    Design a b c := (.crop s rows cols inner : Design a c b).turn

def last (s : Script A C B d) (rows : a ≤ A) (inner : b ≤ B) (cols : c ≤ C) :
    Design a c b := .crop s rows cols inner

theorem middle_cost (s : Script A C B d) (rows : a ≤ A) (inner : b ≤ B) (cols : c ≤ C) :
    (middle s rows inner cols).cost = a*b+2*s.emit.P.work := rfl

theorem last_cost (s : Script A C B d) (rows : a ≤ A) (inner : b ≤ B) (cols : c ≤ C) :
    (last s rows inner cols).cost = s.emit.P.work := rfl

def Fits (s : Design a b c) (n : ℕ) := s.cost ≤ n ∧ area a b c ≤ n

theorem available (s : Design a b c) (good : s.Fits n) :
    s.run.P.Correct ∧ s.run.emit.width a b c ≤ n := by
  rw [Named.width]
  exact ⟨s.checked.1,max_le (s.checked.2.trans good.1) good.2⟩

end Design

abbrev Plans := (a b c limit : ℕ) → Option (Design a b c)

namespace Plans
def choose (P : Plans) (a b c n : ℕ) : Design a b c :=
  (P a b c n).getD (.direct a b c)

def backend (P : Plans) : Backend := fun a b c n => some (P.choose a b c n).run

def Serves (P : Plans) (q : Request) :=
  (P.choose q.a q.b q.c q.limit).Fits q.limit

theorem meets {P : Plans} {q : Request} (ok : P.Serves q) :
    P.backend.Meets q := ⟨_,rfl,Design.available _ ok⟩

theorem served {P : Plans} {q : Request} {s : Design q.a q.b q.c}
    (hit : P q.a q.b q.c q.limit = some s) (good : s.Fits q.limit) :
    P.Serves q := by rw [Serves,choose,hit];exact good

theorem direct {P : Plans} {q : Request}
    (skip : P q.a q.b q.c q.limit = none)
    (small : 2*(q.a*q.c*q.b) ≤ q.limit) (side : area q.a q.b q.c ≤ q.limit) :
    P.Serves q := by rw [Serves,choose,skip];exact ⟨small,side⟩

end Plans
end ThinMatmul.WordRAM
