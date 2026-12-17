import ThinMatmul.LayerProduct

/-!
# Signed permutations, reindexing and zero padding

A wire names a single source and scalar, or is missing for a zero
coordinate. Tensor products of wire maps need just one wiring step.
-/
namespace ThinMatmul.Layer
open Lean.Grind ThinMatmul.SpareCopies ThinMatmul.GradedMoments
universe u v
variable {K : Type u} [CommRing K] {S T I J : Type} {h P : Nat}
variable {A : Type v} [CommRing A] [LE A]

abbrev Wire (K : Type u) (S T : Type) := T → Option (S × K)

namespace Wire

def eval (w : Wire K S T) (x : S → K) (t : T) :=
  match w t with
  | none => 0
  | some a => a.2 * x a.1

def product (w : Wire K S T) (u : Wire K I J) : Wire K (S × I) (T × J) :=
  fun z => do
    let a ← w z.1
    let b ← u z.2
    some ((a.1,b.1),a.2*b.2)

theorem eval_product (w : Wire K S T) (u : Wire K I J) :
    eval (product w u) = kron (eval w) (eval u) := by
  funext x z
  unfold kron eval product
  cases hw : w z.1 <;> cases hu : u z.2 <;> simp [Semiring.mul_zero,Semiring.mul_assoc]

def idWire : Wire K S S := fun i => some (i,1)

theorem eval_id : eval (idWire (K := K) (S := S)) = id := by
  funext x s
  simp [eval,idWire,Semiring.one_mul]

def block (bias : Bias A) (w : Wire K S S) : Block K S A P :=
  Block.raw (fun i => (w i).getD (i,0)) ⟨bias.bit [],[],bias.balance []⟩ rfl

theorem run_block (bias : Bias A) (w : Wire K S S) :
    (block (P := P) bias w).run = eval w := by
  funext v s
  change (Row.single (P := P) ((w s).getD (s,0)).1 ((w s).getD (s,0)).2).eval v = _
  rw [Row.eval_single]
  cases hw : w s <;> simp [eval, hw, Semiring.zero_mul]

def swapWire (p : Nat) : Wire K (Slots h I) (Slots h I) :=
  fun z => some ((partner p z.1,z.2),if left p z.1 then -1 else 1)

theorem eval_swap (p : Nat) :
    eval (swapWire (h := h) (I := I) (K := K) p) = swap p := by
  funext v z
  rw [show swap p v z = swap p v (z.1,z.2) by rfl,swap_signed]
  simp only [eval,swapWire]
  split <;> grind

def widen : Wire K (Fin h × I) (Slots h I) := fun z =>
  if hi : z.1.val < h then some ((⟨z.1.val,hi⟩,z.2),1) else none

def narrow : Wire K (Slots h I) (Fin h × I) := fun z => some ((z.1.castSucc,z.2),1)

theorem eval_widen :
    eval (widen (h := h) (I := I) (K := K)) = pad := by
  funext v z
  by_cases hz : z.1.val < h <;> simp [eval,widen,pad,hz,Semiring.one_mul]

theorem eval_narrow (v : Vec K (Fin h × I)) :
    eval narrow (pad v) = v := by
  funext z
  simp [eval,narrow,pad,Semiring.one_mul]

variable {m : Nat}
abbrev Family (K : Type u) [CommRing K] (h m : Nat) := (a : Factor K) →
  Wire K (Fin h × a.idx) (Fin m × a.idx)

def tensor (w : Family K h m) :
    (l : List (Factor K)) → Wire K (cells h l) (cells m l)
  | [] => fun _ => some ((),1)
  | a :: l => product (w a) (tensor w l)

theorem eval_tensor (w : Family K h m) (l : List (Factor K)) :
    eval (tensor w l) = axes (h := h) (k := m) (fun a => eval (w a)) l := by
  induction l with
  | nil => exact eval_id (S := Unit)
  | cons a l ih =>
    simp only [tensor, axes, cells, eval_product, ih]

def swaps (h p : Nat) (l : List (Factor K)) : Wire K (cells (h+1) l) (cells (h+1) l) :=
  tensor (h := h+1) (m := h+1) (fun _ => swapWire p) l

def pads (h : Nat) (l : List (Factor K)) : Wire K (cells h l) (cells (h+1) l) :=
  tensor (h := h) (m := h+1) (fun _ => widen) l

def crop (h : Nat) (l : List (Factor K)) : Wire K (cells (h+1) l) (cells h l) :=
  tensor (h := h+1) (m := h) (fun _ => narrow) l

theorem swaps_eq (h p : Nat) (l : List (Factor K)) :
    eval (swaps h p l) = axes (swapAxis h p) l := by
  rw [swaps,eval_tensor]
  simp only [eval_swap]
  rfl

theorem pads_eq (h : Nat) (l : List (Factor K)) :
    eval (pads h l) = axes (padding h) l := by
  rw [pads,eval_tensor]
  simp only [eval_widen]
  rfl

theorem crop_pad (h : Nat) (l : List (Factor K)) (v : Vec K (cells h l)) :
    eval (crop h l) (axes (padding h) l v) = v := by
  rw [crop,eval_tensor]
  induction l with
  | nil => rfl
  | cons a l ih =>
    funext z
    change eval narrow
      (fun i : Slots h a.idx => axes _ l (fun y =>
        pad (fun k => axes (padding h) l (fun u => v (k,u)) y) i) z.2) z.1 = v z
    simp only [eval,narrow,Semiring.one_mul,pad,Fin.val_castSucc,z.1.1.isLt,dite_true]
    exact congrFun (ih (fun u => v (z.1,u))) z.2

end Wire
end ThinMatmul.Layer
