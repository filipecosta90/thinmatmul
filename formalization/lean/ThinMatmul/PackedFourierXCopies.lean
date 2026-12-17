import ThinMatmul.PackedFourierXRows
import ThinMatmul.PackedFourierXGrade

/-! Place a bundle of Fourier roots in the reserved diagonal. The
active address consumes only the digits required for this bundle.
Every unused suffix is independent and so can be processed in parallel. -/
namespace ThinMatmul.PackedFourier.X
open Lean.Grind SpareCopies Layer
open Fourier (Digit modulus root)
open Copies (major minor)
universe u
variable {K : Type u} [CommRing K] {C t h D : Nat}

def put (hp : 0<h) : (r : Nat) → Fin (h^r) → addresses h r
  | 0, _ => ()
  | r+1, i =>
    let z := Fin.cast (show h^(r+1) = h*h^r from Nat.pow_succ') i
    (major (Nat.pow_pos hp) z, put hp r (minor (Nat.pow_pos hp) z))

theorem put_inj (hp : 0<h) (r : Nat) : Function.Injective (put hp r) := by
  induction r with
  | zero =>
    intro i j _
    have hi := i.isLt
    have hj := j.isLt
    change i.val < 1 at hi
    change j.val < 1 at hj
    apply Fin.ext; omega
  | succ r ih =>
    intro i j e
    let x := Fin.cast (show h^(r+1) = h*h^r from Nat.pow_succ') i
    let y := Fin.cast (show h^(r+1) = h*h^r from Nat.pow_succ') j
    have a : major (Nat.pow_pos hp) x = major (Nat.pow_pos hp) y :=
      congrArg Prod.fst e
    have b : minor (Nat.pow_pos hp) x = minor (Nat.pow_pos hp) y :=
      ih (congrArg Prod.snd e)
    have c : x = y := by
      rw [← Copies.join_split (Nat.pow_pos hp) x]
      rw [a,b,Copies.join_split]
    have eq := congrArg Fin.val c
    exact Fin.ext eq

def stripe {r : Nat} (hp : 0<h) (fit : r ≤ D) (i : Fin (h^D)) :
    Fin (h^(D-r)) × addresses h r :=
  let z := Fin.cast (show h^D = h^(D-r)*h^r by rw [← Nat.pow_add,Nat.sub_add_cancel fit]) i
  (major (Nat.pow_pos hp) z, put hp r (minor (Nat.pow_pos hp) z))

theorem stripe_inj {r : Nat} (hp : 0<h) (fit : r ≤ D) : Function.Injective (stripe hp fit) := by
  let e : h^D = h^(D-r)*h^r := by rw [← Nat.pow_add,Nat.sub_add_cancel fit]
  intro i j eq
  let x := Fin.cast e i
  let y := Fin.cast e j
  have a : major (Nat.pow_pos hp) x = major (Nat.pow_pos hp) y := congrArg Prod.fst eq
  have b : minor (Nat.pow_pos hp) x = minor (Nat.pow_pos hp) y :=
    put_inj hp r (congrArg Prod.snd eq)
  have c : x = y := by
    rw [← Copies.join_split (Nat.pow_pos hp) x]
    rw [a,b,Copies.join_split]
  have val := congrArg Fin.val c
  exact Fin.ext val

theorem space_append (l r : List (SpareCopies.Factor K)) : space h (l++r) = space h l * space h r := by
  induction l with
  | nil => simp [space]
  | cons a l ih => simp [space,ih,Nat.mul_assoc]

theorem size_order (ds : List (Digit K)) :
    space h (Fourier.factors ds) = (h+1)^ds.length * modulus ds := by
  induction ds with
  | nil => simp [space,modulus,Fourier.factors]
  | cons a ds ih =>
    change (h+1) * (Schedule.fin a.n).size * space h (Fourier.factors ds) = _
    rw [Schedule.size_fin,ih,modulus,List.length_cons,Nat.pow_succ]
    simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

variable (ds : List (Digit K))
theorem size_bundle (h t : Nat) :
    (Layout.cellSchedule h (bundle ds t)).size = (h+1)^(t*ds.length)*(modulus ds)^t := by
  rw [Layout.cell_size]
  induction t with
  | zero => simp [bundle,space]
  | succ t ih =>
    rw [bundle,space_append,size_order,ih,Nat.succ_mul,Nat.pow_add,Nat.pow_succ]
    simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

section Rows
variable (q : Transform K C) (len : q.n = modulus ds) (ζ : q.root = root ds)
    (G : MultiState.Config t) (side : ∀ i, (G.factors i).output = .x)
    (hp : 0<h) (fit : digits (bundle ds t) ≤ D)

open Classical in
noncomputable def load (i : Fin (h^D)) (x : Fin t → Nat) (p : Fin (h^(D-digits (bundle ds t)))) :
    Vec K (cells h (bundle ds t)) :=
  fun z => if stripe hp fit i = (p,(SpareCopies.unpack h _ z).1) then
    inputs ds t x (SpareCopies.unpack h _ z).2 else 0

theorem loaded (i j : Fin (h^D)) (x : Fin t → Nat) :
    readCopy h _ (stripe hp fit j).2 (load ds hp fit i x (stripe hp fit j).1) =
      if i = j then inputs ds t x else fun _ => 0 := by
  classical
  funext z
  simp only [readCopy,Function.comp_apply,load,unpack_position,
    (stripe_inj hp fit).eq_iff]
  split <;> rfl

noncomputable def fetch (j : Fin (h^D)) (w : Fin t → Nat)
    (y : Vec K (cells (h+1) (bundle ds t))) :=
  (layout ds q len w).elim 0 (readCopy (h+1) _ (widen h _ (stripe hp fit j).2) y)

include ζ side in
theorem chunk (ok : Fourier.compatible ds) (i j : Fin (h^D)) (x w : Fin t → Nat) :
    let l := bundle ds t
    let v := load ds hp fit i x (stripe hp fit j).1
    let y := scale (q.inv^t) (layers h 1 l (axes (padding h) l v))
    fetch ds q len hp fit j w y =
      MultiTensor.delta i j * linear G (fun _ => q) .x x w := by
  dsimp only
  let v := load ds hp fit i x (stripe hp fit j).1
  have he := (independent_copies (bundle ds t) v).1 (stripe hp fit j).2
  dsimp only [v] at he
  rw [loaded] at he
  have e := padded ds q len ζ G side ok x w
  unfold fetch
  cases o : layout ds q len w with
  | none => rw [o] at e; simp only [Option.elim_none] at e ⊢; rw [← e,Semiring.mul_zero]
  | some k =>
    rw [o] at e
    simp only [Option.elim_some] at e ⊢
    change q.inv^t * readCopy _ _ _ _ k = _
    refine (congrArg (fun u => q.inv^t * u k) he).trans ?_
    by_cases a : i = j
    · rw [ite_eq_left a,e,MultiTensor.delta,ite_eq_left a,Semiring.one_mul]
    · rw [ite_eq_right a,(tensor_linear _).zero,MultiTensor.delta,ite_eq_right a,Semiring.zero_mul,Semiring.mul_zero]

end Rows
end ThinMatmul.PackedFourier.X
