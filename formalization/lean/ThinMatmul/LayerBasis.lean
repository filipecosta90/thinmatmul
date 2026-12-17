import ThinMatmul.LayerHeld

/-!
# Numbered bases

Number a disjoint union of rectangular grids and convert an
invertible change of coordinates into its square matrix.
-/
namespace ThinMatmul.Layer
open Lean.Grind ThinMatmul.Panel ThinMatmul.SpareCopies
open ThinMatmul.Copies (combine major minor)
universe u
variable {K : Type u} [Field K] {I J : Type} {m n p : Nat}

structure Numbering (I : Type) (m : Nat) where
  idx : I → Fin m
  elt : Fin m → I
  read : ∀ i, elt (idx i) = i
  put : ∀ j, idx (elt j) = j

namespace Numbering
variable (e : Numbering I m)

def cast (eq : m = n) : Numbering I n := eq ▸ e

def single (n : Nat) : Numbering (Fin n) n := ⟨id,id,fun _ => rfl,fun _ => rfl⟩

def pair (m n : Nat) : Numbering (Fin m × Fin n) (m*n) where
  idx i := combine i.1 i.2
  elt i := (major (MultiTerminal.width_pos i) i,minor (MultiTerminal.width_pos i) i)
  read i := by
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2.isLt
    simp [major,minor,combine,Nat.mul_comm i.1.val n,
      Nat.mul_add_div hn,Nat.div_eq_of_lt i.2.isLt,Nat.mod_eq_of_lt i.2.isLt]
  put i := Copies.join_split (MultiTerminal.width_pos i) i

def sum (f : Numbering J n) : Numbering (I ⊕ J) (m+n) where
  idx := Sum.elim (fun i => Fin.castAdd n (e.idx i)) (fun j => Fin.natAdd m (f.idx j))
  elt := Fin.addCases (motive := fun _ => I ⊕ J) (fun i => .inl (e.elt i))
    (fun j => .inr (f.elt j))
  read x := by cases x <;> simp [e.read,f.read]
  put x := by
    induction x using Fin.addCases <;> simp [e.put,f.put]

theorem injected : Function.Injective e.idx :=
  fun i j h => by simpa only [e.read] using congrArg e.elt h

end Numbering

namespace Power

theorem linear_sum {I J : Type} (f : (I → K) → J → K) (hf : Linear f) (l : List I)
    (v : I → I → K) (j : J) :
    total l (fun i => f (v i) j) = f (fun k => total l (fun i => v i k)) j := by
  induction l with
  | nil => simp only [total_nil,hf.zero]
  | cons i l ih =>
    simp only [total_cons,ih]
    exact (congrFun (hf.add (v i) (fun k => total l (fun u => v u k))) j).symm

def matrix (f : Op K (Fin p)) : Vandermonde.Matrix K p := fun i j => f (delta j) i

theorem matrix_apply (f : Op K (Fin p)) (hf : Linear f) (v : Fin p → K) :
    Vandermonde.apply (matrix f) v = f v := by
  funext i
  let x := fun j => scale (v j) (delta j)
  have eq : (fun k => total (List.finRange p) (fun j => x j k)) = v := by
    funext k
    refine Eq.trans ?_ (Vandermonde.delta k v)
    apply total_congr
    intro j _
    exact CommSemiring.mul_comm _ _
  refine Eq.trans ?_ ((linear_sum f hf (List.finRange p) x i).trans
    (congrArg (fun y => f y i) eq))
  apply total_congr
  intro j _
  unfold x
  rw [hf.mul]
  exact CommSemiring.mul_comm _ _

theorem matrix_inverse (f g : Op K (Fin p)) (hf : Linear f) (fg : ∀ v, f (g v) = v) :
    Vandermonde.Inverse (matrix f) (matrix g) := by
  intro i j
  exact congrFun ((matrix_apply f hf (g (delta j))).trans (fg _)) i

theorem inverse_linear {f g : Op K (Fin p)} (hg : Linear g)
    (fg : ∀ v, f (g v) = v) (gf : ∀ v, g (f v) = v) : Linear f := by
  have hinj : Function.Injective g := fun x y e => by simpa only [fg] using congrArg f e
  constructor
  · intro x y
    apply hinj
    rw [gf,hg.add,gf,gf]
  · intro a x
    apply hinj
    rw [gf,hg.mul,gf]

def ofIso (A : Iso K (Fin p)) : Square K p :=
  ⟨matrix A.f, matrix A.g, matrix_inverse _ _ A.lf A.fg, matrix_inverse _ _ A.lg A.gf⟩

def dual (M : Square K p) : Square K p :=
  ⟨transpose M.rev,transpose M.mat,inverse_transpose M.lr,inverse_transpose M.rl⟩

end Power
end ThinMatmul.Layer
