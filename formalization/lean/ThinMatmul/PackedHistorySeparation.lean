import ThinMatmul.PackedHistoryTest

/-!
The three histories run independently, including each update of the
active roots. A triangular obstruction or a failed packed test at
any position kills the product, regardless of all subsequent choices.
-/
namespace ThinMatmul.PackedHistory
variable {R : Type} [DecidableEq R] {B : Nat} {b : Batch} {l : List Batch}

def Batch.left (b : Batch) := b.held + (1 : Fin 3)
def Batch.right (b : Batch) := b.held + (2 : Fin 3)

theorem Batch.roles (b : Batch) (a : Fin 3) : a = b.held ∨ a = b.left ∨ a = b.right :=
  (show ∀ i j : Fin 3, i = j ∨ i = j+1 ∨ i = j+2 by decide) a b.held

abbrev Triple (A : Type) := Fin 3 → A

abbrev same {A : Type} (x : A) : Triple A := fun _ => x

def Aligned {A : Type} (x : Triple A) := ∀ a c, x a = x c

theorem same_iff {A : Type} {x : Triple A} : Aligned x ↔ x = same (x 0) :=
  ⟨fun h => funext fun a => h a 0, fun eq a c => (congrFun eq a).trans (congrFun eq c).symm⟩

def inputs (B : Nat) (p : Columns) (x : Triple (History l)) : Integers :=
  fun a i => numbers B p (x a) a i

def outputs (X Y : Integers) : Integers := fun a i => X a i + Y a i

def triangular (u v : List R) := v.all fun a => decide (a ∈ u)

theorem triangular_iff (A : Active R b) (h g : Rank b) :
    triangular (A.exchange h) (A.exchange g) = true ↔ h = g := by
  simp only [triangular, List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun hs => A.agree (fun {_} => hs _), fun eq _ h => eq ▸ h⟩

/-- Count the surviving triples subject to triangularity of the
reader block. Every test uses data from the individual legs only. -/
def checks (B : Nat) (X Y Z : Integers) :
    {l : List Batch} → Triple (Policy R l) → Triple Columns → Triple (History l) → Nat
  | [], _, _, _ => 1
  | b::l, P, p, x =>
    let u := fun a => (P a).1.exchange (x a).1
    if triangular (u b.left) (u b.right) then
      surviving B l (p b.left) (x b.left).1 (x b.right).1 X Y Z *
      checks B X Y Z (fun a => (P a).2 (u a))
        (fun a => push B (p a) (x a).1) (fun a => (x a).2)
    else 0

def copies (B : Nat) (P : Policy R l) (p : Columns) (Y : Integers) (x : Triple (History l)) :=
  let X := inputs B p x
  checks B X Y (outputs X Y) (same P) (same p) x

def fits (B : Nat) (l : List Batch) := ∀ b ∈ l, width B b ≤ B

theorem live_head (hb : 4 ≤ B) (room : width B b ≤ B) (P : Policy R (b::l)) (p : Columns)
    (Y : Integers) (x : Triple (History (b::l))) (nonzero : copies B P p Y x ≠ 0) :
    ∀ a, (x a).1 = (x b.held).1 := by
  let X := inputs B p x
  have hy : ∀ i, X b.held i =
      numbers B p (l := b::l) ((x b.held).1, (x b.held).2) b.held i := fun _ => rfl
  unfold copies at nonzero
  rw [checks] at nonzero
  dsimp only [same] at nonzero
  split at nonzero
  · rename_i h
    have e := (triangular_iff _ _ _).mp h
    have ok : surviving B l p (x b.left).1 (x b.right).1 X Y (outputs X Y) ≠ 0 := by
      intro hz
      rw [hz, Nat.zero_mul] at nonzero
      contradiction
    rw [e, batch_test p (x b.held).1 (x b.right).1 (x b.held).2 Y hb room X (outputs X Y)
      hy (fun _ => rfl)] at ok
    have eq : (x b.held).1 = (x b.right).1 := by
      split at ok
      · assumption
      · contradiction
    intro a
    rcases b.roles a with ha|ha|ha
    · rw [ha]
    · rw [ha, e, eq]
    · rw [ha, eq]
  · contradiction

theorem common_head (hb : 4 ≤ B) (room : width B b ≤ B) (P : Policy R (b::l)) (p : Columns)
    (Y : Integers) (r : Rank b) (x : Triple (History l)) :
    copies B P p Y (fun a => (r, x a)) =
      copies B (P.2 (P.1.exchange r)) (push B p r) Y x := by
  let X := inputs B p (l := b::l) fun a => (r, x a)
  have e : X = inputs B (push B p r) x := by
    funext a i
    exact congrFun (congrFun (numbers_push B p r (x a)) a) i
  have test := batch_test p r r (x b.held) Y hb room X (outputs X Y)
    (fun _ => rfl) (fun _ => rfl)
  rw [ite_eq_left rfl] at test
  change checks B X Y (outputs X Y) _ _ _ = _
  rw [checks]
  dsimp only [same]
  rw [ite_eq_left ((triangular_iff P.1 r r).mpr rfl), test, Nat.one_mul, e]
  rfl

/-- Nonzero implies common ranks, by induction through the first
potential disagreement. The initial active lists may be arbitrary. -/
theorem live (hb : 4 ≤ B) (room : fits B l) (P : Policy R l) (p : Columns)
    (Y : Integers) (x : Triple (History l)) (nonzero : copies B P p Y x ≠ 0) : Aligned x := by
  induction l generalizing p with
  | nil => intro a c; cases x a; cases x c; rfl
  | cons b l ih =>
    have h := live_head hb (room b (by simp)) P p Y x nonzero
    let y : Triple (History l) := fun a => (x a).2
    have e : x = fun a => ((x b.held).1, y a) :=
      funext fun a => Prod.ext (h a) rfl
    rw [e, common_head hb (room b (by simp))] at nonzero
    have t := ih (fun a ha => room a (List.mem_cons_of_mem b ha)) _ _ _ nonzero
    exact fun a c => Prod.ext ((h a).trans (h c).symm) (t a c)

theorem diagonal (hb : 4 ≤ B) (room : fits B l) (P : Policy R l) (p : Columns)
    (Y : Integers) (x : History l) : copies B P p Y (same x) = 1 := by
  induction l generalizing p with
  | nil => rfl
  | cons b l ih =>
    obtain ⟨r, x⟩ := x
    exact (common_head hb (room b (by simp)) P p Y r (same x)).trans
      (ih (fun a ha => room a (List.mem_cons_of_mem b ha)) _ _ _)

/-- Exactly one copy on each diagonal and none off the diagonal. -/
theorem separation (hb : 4 ≤ B) (room : fits B l) (P : Policy R l)
    (Y : Integers) (x : Triple (History l)) :
    (Aligned x → copies B P empty Y x = 1) ∧ (¬ Aligned x → copies B P empty Y x = 0) := by
  constructor
  · intro h
    rw [same_iff.mp h]
    exact diagonal hb room _ _ _ _
  · intro ne
    by_cases h : copies B P empty Y x = 0
    · exact h
    · exact (ne (live hb room _ _ _ _ h)).elim

end ThinMatmul.PackedHistory
