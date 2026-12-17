import AddressPriceBuild
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
namespace ThinMatmul.LiveCap.Inventory.Address
open PackedBranch (Job Layout Dots Shapes Plan Pooled Pools returned)
open PackedBranch.Parallel (Method Flow Relabel Frame)
open IntegralAlgebra (K)
open Adaptive (cfg)
open PackedHistory (Rank)
open BlockVariance (Move)
open ReaderSwap (Digit)
open Cascade.Compile (Poly)
variable {m s n k d N p b c : ℕ} {hm : 0 < m} {j : Job} {a : RunClock.Config}
  {u : Method (K hm) j} {e : Stamp} {es : List Stamp}
  {X Y Z : Type} {jobs : List Job} {F G : Shapes s} {V W : Dots}
  {q : Plan s jobs F G} {z : Adaptive}


def Line.up (r : Line p) (h : p ≤ b) : Line b :=
  match r with
  | .copy k => .copy k
  | .apply c => .apply (c.weaken h)

theorem Line.emit_up (r : Line p) (h : p ≤ b) : (r.up h).emit = r.emit := by
  cases r <;> rfl

namespace Build

theorem page_append (a b : List (Line p)) :
    (page (a++b)).1 = (page a).1 ++ (page b).1 := by
  induction a with
  | nil => simp [page]
  | cons h t ih => simp [page,ih]

theorem page_collect {A : Type} {f : A → List (Line p)} {g : A → Page}
    (h : ∀ i, (page (f i)).1 = g i) (t : List A) :
    (page (t.flatMap f)).1 = t.flatMap g := by
  induction t with
  | nil => rfl
  | cons a t ih => rw [List.flatMap_cons,page_append,h,ih,List.flatMap_cons]

def Scripts (b : ℕ) (f : Flow (K hm) s W q V) :=
  ∀ i, {r : List (Line b) // (page r).1 = addresses hm i f}

def fork {l : Layout s j} {tail : ∀ h, Plan s jobs (l.next h) G}
    (f : Frame (K hm) j V) (g : ∀ h, Flow (K hm) s W (tail h) (f.leave l h))
    (head : Entry f.openAt p) (c : p ≤ b) (next : ∀ h, Scripts b (g h)) :
    Scripts b (Flow.fork (tail:=tail) f g) := by
  intro i
  let rows := fun h => (next h i).val
  refine ⟨(head i).val.up c :: (List.finRange j.batch.M).flatMap rows, ?_⟩
  rw [page,addresses]
  dsimp only
  rw [Line.emit_up,(head i).property]
  exact congrArg (List.cons _) (page_collect (f:=rows) (g:=fun h => addresses hm i (g h))
    (fun h => (next h i).property) _)

def recover {X Y : Type} {f : X → Y} {x : Option X} {y : Y}
    (eq : x.map f = some y) : {z : X // x = some z ∧ f z = y} := by
  cases x with
  | none => contradiction
  | some z => exact ⟨z,rfl,Option.some.inj eq⟩

def assemble (hn : 513 ≤ n) (a : RunClock.Config) (fuel : ℕ)
    {jobs : List Job} {F G : Shapes s} {V : Dots} {rs : List Stamp}
    {ws : List (List Stamp)} {p : ℕ} (q : Plan s jobs F G)
    (x : Board s n ws.length (rs++ws.flatten) V)
    (v : Checked hm a W rs ws q x)
    (hit : attempt hm hn a W fuel rs ws q x = some v)
    (nn : n ≤ N) (hs : s ≤ 2*N) (hk : ws.length ≤ 2*N)
    (deck : DeckOK N (rs++ws.flatten)) (hx : Supported p x)
    (budget : 2*(p+fuel*quantum N)+quantum N ≤ b) :
    Scripts b v.val := by
  cases fuel with
  | zero => simp [attempt] at hit
  | succ fuel =>
    rw [Nat.succ_mul fuel] at budget
    cases rs with
    | nil =>
      cases ws with
      | nil =>
        cases q with
        | done =>
          rw [attempt] at hit
          split at hit
          · obtain rfl := Option.some.inj hit
            intro i
            exact ⟨[.copy (W i)],rfl⟩
          · contradiction
        | fork | sort => simp [attempt] at hit
      | cons rs ws =>
        rw [attempt] at hit
        obtain ⟨q',eq,rfl⟩ := recover hit
        rw [List.length_cons] at hk
        exact assemble hn a fuel _ _ q' eq nn hs (by omega) deck (renewed x hx hs) (by omega)
    | cons e rs =>
      cases q with
      | done | sort => simp [attempt] at hit
      | fork l tail =>
        rw [attempt] at hit
        split at hit <;> [rename_i stamp; contradiction]
        split at hit <;> [rename_i small; contradiction]
        split at hit <;> [rename_i wide; contradiction]
        dsimp only at hit
        split at hit <;> [rename_i ok; contradiction]
        obtain rfl := Option.some.inj hit
        have sm := small.trans (Nat.pow_le_pow_left nn _)
        have hi := fun i => (wide i).trans (Nat.pow_le_pow_left nn _)
        refine fork _ _ (play_ok x l (methodFor hm stamp).property.1 hx hs hk deck sm hi)
          (by omega) ?_
        intro r
        exact assemble hn a fuel _ _ _ (Option.some_get (ok r)).symm nn hs hk
          (DeckOK.rest (e:=e) deck)
          (advance_ok x l r (methodFor hm stamp).property.1 hx hs hk deck sm hi) (by omega)
termination_by fuel

end Build

end ThinMatmul.LiveCap.Inventory.Address
