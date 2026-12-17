import ThinMatmul.LayerPower

/-!
# Cropped tensor powers with reserved copy digits

The input crop may differ from copy to copy. An injection places
the retained input words in the square transform, after which one
tensor instruction computes every requested row simultaneously.
The coded coordinates and the final outputs share one Fin N buffer.
-/
namespace ThinMatmul.Layer.Power
open Lean.Grind ThinMatmul.Panel ThinMatmul.DisjointRecovery ThinMatmul.Interpolate
open ThinMatmul.SpareCopies
universe u
variable {K : Type u} [Field K] {P d m h N : Nat}

variable (M : Square K P)

def unpackCell (h : Nat) : (d : Nat) → cells h (factors M d) → Word d (Fin h) × Word d (Fin P)
  | 0, _ => (Fin.elim0, Fin.elim0)
  | d+1, z =>
    let y := unpackCell h d z.2
    (Fin.cases z.1.1 y.1,Fin.cases z.1.2 y.2)

theorem read_cell (j : Word d (Fin h)) (x : Word d (Fin P)) :
    unpackCell M h d (cell M h j x) = (j,x) := by
  induction d with
  | zero => exact Prod.ext (funext fun i => Fin.elim0 i) (funext fun i => Fin.elim0 i)
  | succ d ih =>
    let u := fun i : Fin d => j i.succ
    let v := fun i : Fin d => x i.succ
    change (Fin.cases (motive := fun _ => Fin h) (j 0) (unpackCell M h d (cell M h u v)).1,
      Fin.cases (motive := fun _ => Fin P) (x 0) (unpackCell M h d (cell M h u v)).2) = _
    rw [ih]
    exact Prod.ext (funext fun i => Fin.cases rfl (fun _ => rfl) i)
      (funext fun i => Fin.cases rfl (fun _ => rfl) i)

abbrev Addr (d h P : Nat) := Word d (Fin h) × Word d (Fin P)

def alphabet (h d : Nat) : Schedule (Word d (Fin h)) :=
  ⟨indices (Schedule.fin h) d, indices_cover _⟩

def outputLayout (cap : ((h+1)*P)^d ≤ N) : Layout (Addr d h P) (Fin N) :=
  Layout.ofSchedule ((alphabet h d).pair (alphabet P d)) (by
    rw [Schedule.size_pair]
    have size (a : Nat) : (alphabet a d).size = a^d := by
      simp only [alphabet,Schedule.size,indices_size,Schedule.fin,List.length_finRange]
    rw [size,size,← Nat.mul_pow]
    exact Nat.le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _) cap)

structure Crop (d h m P N : Nat) where
  place : Word d (Fin h) → Word d (Fin m) → Word d (Fin P)
  inj : ∀ j, Function.Injective (place j)
  keep : Word d (Fin h) → Word d (Fin m) → Bool
  read : Word d (Fin h) → Word d (Fin m) → Fin N

variable (c : Crop d h m P N)

def lookup (j : Word d (Fin h)) (w : Word d (Fin P)) : Option (Word d (Fin m)) :=
  (indices (Schedule.fin m) d).find? fun i => decide (c.place j i = w)

def input : Wire K (Fin N) (cells h (factors M d)) := fun z =>
  let y := unpackCell M h d z
  match lookup c y.1 y.2 with
  | none => none
  | some i => if c.keep y.1 i then some (c.read y.1 i,1) else none

theorem input_eq (j : Word d (Fin h)) (w : Word d (Fin P)) (v : Fin N → K) :
    Wire.eval (input M c) v (cell M h j w) =
    total (indices (Schedule.fin m) d) (fun i =>
      if c.place j i = w then (if c.keep j i then v (c.read j i) else 0) else 0) := by
  simp only [Wire.eval,input,read_cell]
  cases e : lookup c j w with
  | none =>
    have h := List.find?_eq_none.mp e
    have no : ∀ i, ¬c.place j i = w := fun i eq => h i (indices_cover _ _) (_root_.decide_eq_true eq)
    simp [no,total_zero]
  | some i =>
    have e' := List.find?_some e
    have found : c.place j i = w := _root_.of_decide_eq_true e'
    have matchI (u) : c.place j u = w ↔ i = u :=
      ⟨fun hu => c.inj j (found.trans hu.symm),fun eq => by subst u; exact found⟩
    symm
    refine Eq.trans ?_ ((total_delta _ (indices_nodup (Schedule.fin m) (List.nodup_finRange m) d)
      i _).trans (ite_eq_left (indices_cover _ _)))
    apply total_congr
    intro u _
    simp only [matchI u]
    split
    · subst u; cases c.keep j i <;> simp [Semiring.one_mul]
    · rfl

def job (cap : ((h+1)*P)^d ≤ N) : Job K (Fin N) P :=
  Job.flat h (factors M d) (support M d) (by rwa [space_eq]) (input M c)
    (fun s => match (outputLayout cap).get s with
      | none => none
      | some z => some (cell M h z.1 z.2,1))

theorem transform (cap : ((h+1)*P)^d ≤ N) (v : Fin N → K) (j : Word d (Fin h))
    (w : Word d (Fin P)) :
    (job M c cap).apply v ((outputLayout cap).put (j,w)) =
      total (indices (Schedule.fin m) d) (fun i =>
        prod (fun b => M.mat (w b) (c.place j i b)) *
          (if c.keep j i then v (c.read j i) else 0)) := by
  have out : (job M c cap).apply v ((outputLayout cap).put (j,w)) =
      axes (active h) (factors M d) (Wire.eval (input M c) v) (cell M h j w) := by
    simp [job,Job.flat,Job.apply,Wire.eval,Layout.read,Semiring.one_mul]
  rw [out,apply_eq]
  let coef := fun y : Word d (Fin P) => prod (fun i => M.mat (w i) (y i))
  let val := fun i => if c.keep j i then v (c.read j i) else 0
  have pull (y : Word d (Fin P)) :
      coef y * Wire.eval (input M c) v (cell M h j y) =
      total (indices (Schedule.fin m) d) (fun i =>
        if c.place j i = y then coef (c.place j i) * val i else 0) := by
    rw [input_eq,through_total _ _ (fun x => coef y * x) (Semiring.left_distrib _)]
    apply total_congr
    intro i _
    split
    · rename_i eq; rw [eq]
    · rw [Semiring.mul_zero]
  change total _ (fun y => coef y * Wire.eval (input M c) v (cell M h j y)) = _
  simp only [pull]
  rw [exchange _ _ (fun y i => if c.place j i = y then coef (c.place j i) * val i else 0)]
  apply total_congr
  intro i _
  exact (total_delta _ (indices_nodup (Schedule.fin P) (List.nodup_finRange P) d)
    (c.place j i) _).trans (ite_eq_left (indices_cover _ _))

end ThinMatmul.Layer.Power
