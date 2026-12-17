import ThinMatmul.ReaderPolicyActive

/-!
# Stopping at an invalid internal batch

The test may fail at any depth of the policy. Every selector
after the first bad rank or wrong count acts as the identity on
that word, even if later digit classes happen to be legal.
-/
namespace ThinMatmul.ReaderPolicy
open PackedHistory
variable {R : Type} {l : List Batch}

def Bad (a : Fin 3) (h : Held) (x : R → Bool) (suffix : List Batch) (f : Frame R) :=
  (a = f.batch.held ∧ h f.batch suffix = none) ∨
  (a ≠ f.batch.held ∧ (f.roots.filter x).length ≠ f.batch.k)

theorem after_bad (a : Fin 3) (h : Held) (x : Bits R) (P : Policy R l)
    (u : List (List R)) (t i j : Nat) (f : Frame R) (early : i < j)
    (frame : inspect a h x P u t i = some f)
    (bad : Bad a h (x (t+i)) (l.drop (i+1)) f) :
    inspect a h x P u t j = none := by
  induction l generalizing u t i j with
  | nil => contradiction
  | cons b l ih =>
    obtain ⟨A,P⟩ := P
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero =>
        obtain rfl := Option.some.inj frame
        rcases bad with ⟨hold,fail⟩|⟨read,fail⟩
        · exact bad_rank a h x (b := b) (l := l) (A,P) u t j hold fail
        · exact wrong_count a h x (b := b) (l := l) (A,P) u t j read fail
      | succ i =>
        rw [inspect] at frame ⊢
        cases c : choose a h l A (x t) with
        | none => rfl
        | some v =>
          rw [c] at frame
          rw [show t+(i+1) = t+1+i by omega,List.drop_succ_cons] at bad
          exact ih _ _ _ i j (by omega) frame bad

theorem rejects (a : Fin 3) (h : Held) (x : Bits R) (P : Policy R l)
    (u : List (List R)) (t i : Nat) (f : Frame R)
    (frame : inspect a h x P u t i = some f)
    (bad : Bad a h (x (t+i)) (l.drop (i+1)) f) : recover a h x P t = none := by
  induction l generalizing u t i with
  | nil => contradiction
  | cons b l ih =>
    obtain ⟨A,P⟩ := P
    rw [recover]
    cases i with
    | zero =>
      obtain rfl := Option.some.inj frame
      rcases bad with ⟨hold,fail⟩|⟨read,fail⟩
      · change a = b.held at hold
        change h b l = none at fail
        simp [choose,hold,fail]
      · change a ≠ b.held at read
        change (A.roots.filter (x t)).length ≠ b.k at fail
        simp [choose,read,fail]
    | succ i =>
      rw [inspect] at frame
      cases c : choose a h l A (x t) with
      | none => rfl
      | some v =>
        rw [c] at frame
        rw [show t+(i+1) = t+1+i by omega,List.drop_succ_cons] at bad
        rw [Option.bind_some,ih _ _ _ i frame bad]
        rfl

end ThinMatmul.ReaderPolicy

namespace ThinMatmul.ReaderPolicy.Setup
open Lean.Grind BlockVariance BlockVariance.Reader
open ThinMatmul.SpareCopies (Vec)
universe u
variable {K : Type u} [CommRing K] {N : Nat}
    {l : List (Reader K N)} {a : Reader K N} (s : Setup l)

theorem after_failure (q : Word l) (t : Nat) (f : Frame Nat)
    (frame : s.frame q t = some f)
    (bad : Bad s.leg s.held (s.layout.bits q t) (s.batches.drop (t+1)) f)
    (i : Cursor a l) (k : Fin a.m) (early : t < s.layout.time i k)
    (v : Vec K (Local a)) (j : (a.shape (i.label q)).Point) :
    @Window.Split.map K _ N a.m a.D a.shape a.eq (s.select i k q) v ⟨i.label q,j⟩ =
      v ⟨i.label q,j⟩ :=
  s.invalid i k q (after_bad _ _ _ _ _ _ _ _ _ early frame
    (by rw [Nat.zero_add]; exact bad)) v j

end ThinMatmul.ReaderPolicy.Setup
