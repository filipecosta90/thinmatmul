import ThinMatmul.PackedRestrictionTags

/-! Recover the history test from the three independently filtered
legs. Unequal reader words have already vanished in the split tensor,
so only the first possible disagreement needs the digit test. -/
namespace ThinMatmul.PackedRestriction
open Lean.Grind MultiTensor PackedHistory
open ScanCircuit (sumOn)
attribute [local instance] Semiring.natCast
universe u
variable {K : Type u} [CommRing K] {w : Batch} {l : List Batch} {B : Nat}

def tagSum (B : Nat) (p : Triple PackedHistory.Columns) (x : Triple (History l))
    (s : Triple Slot) : K :=
  sumOn (tags B l) (fun t => three fun a => mark B a (s a) (p a) (x a) t)

theorem factor (B : Nat) (p : PackedHistory.Columns) (x : Triple (History (w::l)))
    (X Y Z : Integers) :
    tagSum B (same p) x (slots X Y Z) =
      (surviving B l p (x w.left).1 (x w.right).1 X Y Z : K) *
        tagSum B (fun a => push B p (x a).1) (fun a => (x a).2) (slots X Y Z) := by
  rw [← single B l p (w := w) (fun a => (x a).1)]
  unfold tagSum
  rw [tags, ← separate]
  apply congr_sum
  intro t _
  exact three_mul _ _

theorem readers_eq {x : Triple (History (w::l))} (h : Compatible (x 0) (x 1) (x 2)) :
    (x w.left).1 = (x w.right).1 := by
  let v : Triple (PackedHistory.Rank w) := fun a => (x a).1
  have eq : legs (v 0) (v 1) (v 2) w.left = legs (v 0) (v 1) (v 2) w.right := h.1
  rw [legs_ext v] at eq
  exact eq

theorem head (hb : 4 ≤ B) (room : width B w ≤ B) (p : PackedHistory.Columns)
    (x : Triple (History (w::l))) (Y : Integers)
    (h : Compatible (x 0) (x 1) (x 2)) :
    let X := inputs B p x
    let s := slots X Y (outputs X Y)
    tagSum B (same p) x s =
      (if (x w.held).1 = (x w.left).1 then (1:K) else 0) *
        tagSum B (fun a => push B p (x a).1) (fun a => (x a).2) s := by
  dsimp only
  rw [factor, ← readers_eq h, batch_test p (x w.held).1 (x w.left).1 (x w.held).2 Y hb room
    (inputs B p x) (outputs (inputs B p x) Y) (fun _ => rfl) (fun _ => rfl)]
  split <;> simp only [Semiring.natCast_one, Semiring.natCast_zero]

variable {R : Type} [DecidableEq R]

theorem check (hb : 4 ≤ B) (room : fits B l) (P : Policy R l) (p : PackedHistory.Columns)
    (x : Triple (History l)) (Y : Integers) (h : Compatible (x 0) (x 1) (x 2)) :
    let X := inputs B p x
    tagSum B (same p) x (slots X Y (outputs X Y)) = (copies B P p Y x : K) := by
  induction l generalizing p with
  | nil =>
    change (1:K)*1*1 + 0 = ((1:Nat) : K)
    rw [Semiring.natCast_one]; grind
  | cons w l ih =>
    have small := room w List.mem_cons_self
    dsimp only
    rw [head hb small p x Y h]
    by_cases eq : (x w.held).1 = (x w.left).1
    · have ha : ∀ a, (x a).1 = (x w.held).1 := by
        intro a
        rcases w.roles a with rfl|rfl|rfl
        · rfl
        · exact eq.symm
        · exact (eq.trans (readers_eq h)).symm
      let y : Triple (History l) := fun a => (x a).2
      have samex : x = fun a => ((x w.held).1,y a) := funext fun a => Prod.ext (ha a) rfl
      have tail : Compatible (y 0) (y 1) (y 2) :=
        h.2 ((ha 0).trans (ha 1).symm) ((ha 1).trans (ha 2).symm)
      have ip : inputs B p x = inputs B (push B p (x w.held).1) y := by
        funext a i
        change numbers B p (l:=w::l) ((x a).1,y a) a i = _
        rw [numbers_push, ha a]; rfl
      rw [ite_eq_left eq, Semiring.one_mul, ip]
      have cp : copies B P p Y x =
          copies B (P.2 (P.1.exchange (x w.held).1)) (push B p (x w.held).1) Y y :=
        (congrArg (copies B P p Y) samex).trans (common_head hb small _ _ _ _ _)
      rw [cp, show (fun a => push B p (x a).1) = same (push B p (x w.held).1)
        from funext fun a => congrArg (push B p) (ha a)]
      exact ih (fun b h' => room _ (List.mem_cons_of_mem w h')) _ _ y tail
    · have hz : copies B P p Y x = 0 := by
        apply Classical.byContradiction
        intro ne
        exact eq (live_head hb small P p Y x ne w.left).symm
      rw [ite_eq_right eq, Semiring.zero_mul, hz, Semiring.natCast_zero]

end ThinMatmul.PackedRestriction
