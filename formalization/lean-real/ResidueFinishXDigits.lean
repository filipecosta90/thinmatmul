import ResidueFinishXAxis
import ResidueFinishXParts

/-! Numeric slots and instructions. Only the statements and proofs use
the algebraic axes. At runtime a slot is a tuple of finite integers. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 6500
namespace ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
open SpareCopies
open Initial.Replay (Decisions)
variable {M : ℕ} (hm : 0 < M)

abbrev Cell (hm : 0 < M) (h : ℕ) (xs : List (Part M)) := cells (h+1) (axes hm xs)

def schedule (h : ℕ) : (xs : List (Part M)) → Schedule (Cell hm h xs)
  | [] => ⟨[()],fun _ => List.mem_cons_self⟩
  | p::xs => ((Schedule.fin (h+1)).pair (Schedule.fin p.size)).pair (schedule h xs)

theorem schedule_eq (h : ℕ) (xs : List (Part M)) :
    schedule hm h xs = Layer.Layout.cellSchedule h (axes hm xs) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rw [schedule,ih]
    rfl

def swap (h k : ℕ) : (xs : List (Part M)) → Cell hm h xs → Cell hm h xs × Bool
  | [], _ => ((),false)
  | _::xs, z =>
    let r := swap h k xs z.2
    (((partner k z.1.1,z.1.2),r.1),if left k z.1.1 then !r.2 else r.2)

theorem swap_eq (h k : ℕ) (xs : List (Part M)) :
    swap hm h k xs = exchange h k (axes hm xs) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    funext z
    rw [swap,ih]
    rfl

def signedRow (h k : ℕ) (xs : List (Part M)) (z : Cell hm h xs) :=
  let w := swap hm h k xs z
  [(w.1,if w.2 then Expr.neg (ident M h) else ident M h)]

def channels (h k : ℕ) (dir : Bool) :
    (xs : List (Part M)) → Moves M (Cell hm h xs)
  | [] => []
  | p::xs => (channels h k dir xs).map inner ++ [outer (localRow h k dir p)]

theorem channels_eq (h k : ℕ) (dir : Bool) (xs : List (Part M)) (u : Decisions (axes hm xs)) :
    channels hm h k dir xs = shear h k dir u := by
  induction xs with
  | nil =>
    change Decisions ([] : Axes hm) at u
    cases u
    rfl
  | cons p xs ih =>
    change Decisions ((digit hm p).factor :: axes hm xs) at u
    cases u with
    | cons e u =>
      change DecidableEq (Fin p.size) at e
      have eq : e = instDecidableEqFin p.size := Subsingleton.elim ..
      subst e
      rw [channels,localRow_eq hm,ih u]
      rfl

def half (h k : ℕ) (xs : List (Part M)) :=
  [signedRow hm h k xs] ++ channels hm h k true xs ++ channels hm h k false xs ++
    channels hm h k true xs

theorem half_eq (h k : ℕ) (xs : List (Part M)) (u : Decisions (axes hm xs)) :
    half hm h k xs = phase h k u := by
  rw [half,phase,channels_eq hm h k true xs u,channels_eq hm h k false xs u]
  have se : signedRow hm h k xs = permute h k (axes hm xs) := by
    funext z
    rw [signedRow,swap_eq]
    rfl
  rw [se]

def body (h : ℕ) (xs : List (Part M)) :=
  half hm h 0 xs ++ half hm h 1 xs

theorem body_eq (h : ℕ) (xs : List (Part M)) (u : Decisions (axes hm xs)) :
    body hm h xs = program h u := by
  rw [body,program,half_eq hm h 0 xs u,half_eq hm h 1 xs u]

def full (h w t : ℕ) (xs : List (Part M)) :=
  body hm h xs ++ [normal M w t]

end ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
