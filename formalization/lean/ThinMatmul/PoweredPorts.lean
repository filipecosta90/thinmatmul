import ThinMatmul.PowerDigits

/-!
# Lifting the left wiring to a tensor power

A powered key exists only if every letter has a live input key.
Consequently the initial coefficient of a product entry is the
product of the individual coefficients, including on padded slots.
-/
namespace ThinMatmul.PowerDigits
open Lean.Grind StoppedList WindowPower Layer
open SpareCopies (Linear scale kron)
universe u
variable {K : Type u} [CommRing K] {J S : Type} {I x y r P : Nat}

def slots (slot : Fin r → S) : (t : Nat) → Fin (r^t) → Tuple S t
  | 0, _ => ()
  | t+1, w => (slot ((wire r).split t w).1, slots slot t ((wire r).split t w).2)

/-- Words of the wrong length have no key. -/
def keys (key : J → Option (Input I x y)) :
    (t : Nat) → List J → Option (Input (I^t) (x^t) (y^t))
  | 0, [] => some (block I x y).unit
  | t+1, j::js => (key j).bind fun i =>
      (keys key t js).map ((block I x y).join t i)
  | _, _ => none

def start (a : Unpadded.Layout J S) (key : J → Option (Input I x y))
    (i : Input I x y) (s : S) : K :=
  (((a.atSlot s).bind key).map (fun j => if i = j then (1:K) else 0)).getD 0

def liftStart (a : Unpadded.Layout J S) (key : J → Option (Input I x y))
    (t : Nat) (i : Input (I^t) (x^t) (y^t)) (s : Tuple S t) : K :=
  (((StoppedList.source a t s).bind (keys key t)).map (fun j => if i = j then (1:K) else 0)).getD 0

variable (a : Unpadded.Layout J S) (fs : List (Step K S P))
    (key : J → Option (Input I x y)) (slot : Fin r → S)

theorem slots_join (t : Nat) (w : Fin r) (w' : Fin (r^t)) :
    slots slot (t+1) ((wire r).join t w w') = (slot w,slots slot t w') := by
  rw [slots,(wire r).proj]

theorem lift_join (t : Nat) (i : Input I x y) (i' : Input (I^t) (x^t) (y^t))
    (s : S) (s' : Tuple S t) :
    liftStart a key (t+1) ((block I x y).join t i i') (s,s') =
      start a key i s * liftStart (K := K) a key t i' s' := by
  simp only [liftStart,start,StoppedList.source]
  cases a.atSlot s with
  | none => exact (Semiring.zero_mul _).symm
  | some j =>
    cases StoppedList.source a t s' with
    | none => exact (Semiring.mul_zero _).symm
    | some js =>
      simp only [Option.bind_some,Option.map_some,keys]
      cases key j with
      | none => exact (Semiring.zero_mul _).symm
      | some z =>
        cases keys key t js with
        | none => exact (Semiring.mul_zero _).symm
        | some z' =>
          simp only [Option.map_some,Option.bind_some,Option.getD_some,(block I x y).join_eq]
          by_cases h : i = z <;> simp [h,Semiring.zero_mul,Semiring.one_mul]

private theorem product_row {T : Type} {f : (S → K) → S → K} {g : (T → K) → T → K}
    (hf : Linear f) (hg : Linear g) (u : S → K) (v : T → K) (s : S) (z : T) :
    kron f g (fun p => u p.1 * v p.2) (s,z) = f u s * g v z := by
  have e : (fun i => g (fun j => u i * v j) z) = scale (g v z) u := by
    funext i
    exact (congrFun (hg.mul (u i) v) z).trans (CommSemiring.mul_comm ..)
  change f (fun i => g (fun j => u i * v j) z) s = _
  rw [e,hf.mul,scale,CommSemiring.mul_comm]

theorem left_join (t : Nat) (i : Input I x y) (i' : Input (I^t) (x^t) (y^t))
    (w : Fin r) (w' : Fin (r^t)) :
    power (Layer.run fs) (t+1) (liftStart a key (t+1) ((block I x y).join t i i'))
        (slots slot (t+1) ((wire r).join t w w')) =
      Layer.run fs (start a key i) (slot w) *
        power (Layer.run fs) t (liftStart a key t i') (slots slot t w') := by
  have lin : Linear (Layer.run fs) := by rw [← series_eq]; exact series_linear _ _
  have e : liftStart (K := K) a key (t+1) ((block I x y).join t i i') =
      fun p => start a key i p.1 * liftStart a key t i' p.2 := by
    funext p
    exact lift_join a key t i i' p.1 p.2
  rw [power,slots_join,e]
  exact product_row lin (power_linear lin t) _ _ _ _

theorem left_zero (i : Input (I^0) (x^0) (y^0)) (w : Fin (r^0)) :
    power (Layer.run fs) 0 (liftStart a key 0 i) (slots slot 0 w) = 1 := by
  rw [(block I x y).single i]
  simp only [power,id_eq,liftStart,StoppedList.source,keys,Option.bind_some,Option.map_some,
    Option.getD_some,ite_true]

end ThinMatmul.PowerDigits
