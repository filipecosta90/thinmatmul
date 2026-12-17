import RamRoots
import RamPolynomial

/-! Compilation on the requested dimensions. The array synthesizer
is isolated behind the single call to s. All dimensions for this call
are found by bounded loops. The interpreter reuses the selected array
at every recursion level. -/
namespace ThinMatmul.WordRAM
open PackedRam (width lanes lanes_pos blocks RoundedRoot)
open Straight (MM Grid)
variable {a b c d e f t h g W C D Z m r p : ℕ}
variable {U : Type} [AddCommGroup U] {l : List (Digit U)} {s : Designer}

structure Kit (C : ℕ) where
  a : ℕ
  b : ℕ
  c : ℕ
  body : Program
  hardware : Image (2*C)

def build (s : Designer) (valid : Valid l) (W h C D t d e f : ℕ) : Option (Kit C) :=
  let g := lanes h (lengthBits 0 l)
  let a := root d t
  let b := root e t
  let c := root (blocks f g) t
  do
    let F ← template s a b c D
    let ic ← makeChip valid W h C
    pure ⟨a,b,c,F,ic⟩

def Kit.run (u : Kit C) (W h t k s d e f : ℕ) :=
  u.body.amplify u.hardware.chip W h (lanes h s) k s u.a u.b u.c t d e f

def Kit.time (u : Kit C) (h t k s d e f : ℕ) :=
  let g := lanes h s
  rootTime d e (blocks f g) t +
    u.body.elapsed u.hardware.chip h g k u.a u.b u.c t

def factoryRate (t C D Z : ℕ) := rootRate t C D (Z+(32+t)*9) * 4

theorem issue_at (src : ∃ Q : MM a b c, s a b c (D*(a*c)) = some (machine Q) ∧
    Q.Correct ∧ Q.work ≤ D*(a*c)) (valid : Valid l) (ht : 0 < t)
    (hh : 0 < h) (hs : 0 < lengthBits 0 l) (fit : lengthBits 0 l ≤ C*h)
    (cap : capacity h C ≤ W) (rows : RoundedRoot d t a) (inner : RoundedRoot e t b)
    (cols : RoundedRoot (blocks f (lanes h (lengthBits 0 l))) t c) :
    ∃ (Q : MM a b c) (v : Image (2*C)),
      build s valid W h C D t d e f = some ⟨a,b,c,machine Q,v⟩ ∧
      Q.Correct ∧ Q.work ≤ D*(a*c) ∧ v.chip.Small h ∧
      v.chip.Correct W h (layout l (lanes h (lengthBits 0 l))) := by
  obtain ⟨Q,hit,good,small⟩ := src
  obtain ⟨v,found,cheap,correct⟩ := makeChip_ok valid hh hs fit cap
  refine ⟨Q,v,?_,good,small,cheap,correct⟩
  simp only [build,(root_at ht rows).1,(root_at ht inner).1,
    (root_at ht cols).1,template,hit,found]
  rfl

theorem estimate_at (src : ∃ Q : MM a b c, s a b c (D*(a*c)) = some (machine Q) ∧
    Q.Correct ∧ Q.work ≤ D*(a*c)) (valid : Valid l) (ht : 0 < t)
    (hh : 0 < h) (budget : 2^(16*h) ≤ d*f) (long : h ≤ f)
    (hs : 0 < lengthBits 0 l) (fit : lengthBits 0 l ≤ C*h)
    (cap : capacity h C ≤ W) (short : e ≤ d) (ha : 0 < a) (hc : 0 < c)
    (rows : RoundedRoot d t a) (inner : RoundedRoot e t b)
    (cols : RoundedRoot (blocks f (lanes h (lengthBits 0 l))) t c)
    (side : area a b c ≤ D*(a*c)) (Z : ℕ) :
    ∃ u, build s valid W h C D t d e f = some u ∧ u.body.Fits u.a u.b u.c ∧
      u.hardware.chip.Small h ∧
      (∀ z ≤ Z*(u.a*u.c)^t, z + u.time h t l.length (lengthBits 0 l) d e f ≤
        factoryRate t C D Z * blocks (d*f*lengthBits 0 l) h) ∧
      ∀ (op : Instance l) (x : Grid d e → U) (y : Grid e f → U),
        u.run W h t l.length (lengthBits 0 l) d e f op.input
          (binary l (lanes h (lengthBits 0 l)) x) (binary l (lanes h (lengthBits 0 l)) y) =
        binary l (lanes h (lengthBits 0 l)) (PackedRam.matrix (bi op.op) x y) := by
  obtain ⟨Q,v,hit,good,small,fast,correct⟩ :=
    issue_at src valid ht hh hs fit cap rows inner cols
  refine ⟨_,hit,machine_fits _,fast,?_,?_⟩
  · intro z hz
    have bound : (machine Q).width a b c ≤ D*(a*c) := by
      rw [Program.width,machine,work_lower]
      exact max_le small side
    have rt := root_time ht ha hc rows inner cols (root_le short rows inner)
    have init := Nat.add_le_add hz rt
    dsimp only at init
    rw [← add_mul] at init
    rw [Kit.time,← add_assoc,factoryRate,mul_assoc (rootRate ..) 4]
    exact (raised_time hh budget hs fit ha hc rows cols fast bound init le_rfl).trans
      (Nat.mul_le_mul_left _ (PackedRam.total_groups d hh hs fit
        (long.trans (Nat.le_mul_of_pos_right f hs))))
  · exact fun op x y => amplify_correct op correct hs (lanes_pos ..)
      ((small_groups hh _).trans long) ha hc Q good t rows.1 inner.1 cols.1 x y

theorem Complete.estimate (src : Complete s) (valid : Valid l) (ht : 0 < t)
    (hh : 0 < h) (budget : 2^(16*h) ≤ d*f) (long : h ≤ f)
    (hs : 0 < lengthBits 0 l) (fit : lengthBits 0 l ≤ C*h)
    (cap : capacity h C ≤ W) (short : e ≤ d) (ha : 0 < a) (hc : 0 < c)
    (rows : RoundedRoot d t a) (inner : RoundedRoot e t b)
    (cols : RoundedRoot (blocks f (lanes h (lengthBits 0 l))) t c)
    (side : area a b c ≤ D*(a*c)) {P : MM a b c}
    (ok : P.Correct) (le : P.work ≤ D*(a*c)) (Z : ℕ) :
    ∃ u, build s valid W h C D t d e f = some u ∧ u.body.Fits u.a u.b u.c ∧
      u.hardware.chip.Small h ∧
      (∀ z ≤ Z*(u.a*u.c)^t, z + u.time h t l.length (lengthBits 0 l) d e f ≤
        factoryRate t C D Z * blocks (d*f*lengthBits 0 l) h) ∧
      ∀ (op : Instance l) (x : Grid d e → U) (y : Grid e f → U),
        u.run W h t l.length (lengthBits 0 l) d e f op.input
          (binary l (lanes h (lengthBits 0 l)) x) (binary l (lanes h (lengthBits 0 l)) y) =
        binary l (lanes h (lengthBits 0 l)) (PackedRam.matrix (bi op.op) x y) := by
  exact estimate_at (src le ok) valid ht hh budget long hs fit cap short ha hc rows inner cols side Z

def executeBy (s : Designer) (valid : Valid l) (W h C D t d e f : ℕ)
    (T X Y : List ℕ) : List ℕ :=
  match build s valid W h C D t d e f with
  | none => []
  | some u => u.run W h t l.length (lengthBits 0 l) d e f T X Y

def polynomial (s : Designer) (p r W h C D t d e f : ℕ) (Q X Y : List ℕ) : List ℕ :=
  if hp : 2 ≤ p then
    executeBy s (Monic.digits_valid hp r) W h C D t d e f (Monic.table p r Q) X Y
  else []

end ThinMatmul.WordRAM
