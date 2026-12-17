import GradedSlots
import InitialInterface
import InitialHeights

/-! A root bundle acts on a single array. Its complementary roots
and the unused part of the shear address are passive indices.
Different bundles can use different encodings in the same array. -/
namespace ThinMatmul.IntegralAlgebra.Initial
open Population (ell)
open SmoothOrders (needed lengthAt Reserved reservation)
open SingleRun.Spare (reserved)
open Layer IntegralLayers WindowPower
noncomputable section
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m n d t p H : ℕ} {gs : SingleRun.Lists} {W : needed n gs → ℕ}
  (R : Reserved n H (lengthAt n gs) p m W)

def countSlots (n d : ℕ) := (radius n+1)^(reserve n d) * (reservation n (2^n))^(2*d)
abbrev Place (n d : ℕ) := Fin (countSlots n d)
def idle (n d t : ℕ) := (reservation n (2^n))^(2*d-t)
def suffixSize (d t : ℕ) := radius n^(reserve n d - SpareCopies.digits (rows R t))
abbrev Slice (n d t : ℕ) := Fin (idle n d t) × Address n d t
abbrev Frame (d t : ℕ) := Fin (idle n d t) × Local R d t

def frameRows (d t : ℕ) :=
  Parallel.copies (idle n d t) (Parallel.copies (suffixSize R d t)
    (Layout.cellSchedule (radius n) (rows R t)))

theorem frame_nd (d t : ℕ) : (frameRows R d t).entries.Nodup :=
  Parallel.distinct _ _ (Parallel.distinct _ _ (unique R t))

variable (fit : t*(n+1) ≤ d*ell n^2) (ht : t ≤ 2*d)

include fit ht in
theorem frame_size : (frameRows R d t).size ≤ countSlots n d := by
  have dig := room R fit
  simp only [frameRows,Parallel.copies,Schedule.size_pair,Schedule.size_fin,idle,suffixSize,
    rows,PackedFourier.X.size_bundle,countSlots]
  rw [SpareCopies.digits_eq,PackedFourier.X.bundle_length,← order R] at *
  let a := t*(roots R).length
  let b := reserve n d - a
  let c := reservation n (2^n)
  let k := 2*d-t
  rw [rows_size] at dig
  have z : b+a = reserve n d := Nat.sub_add_cancel dig
  have e : k+t = 2*d := Nat.sub_add_cancel ht
  have le : (rootTransform R).n ≤ c := (fit_order R).2.1
  calc
    _ ≤ c^k*((radius n+1)^b*((radius n+1)^a*c^t)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)))
    _ = (radius n+1)^(b+a)*c^(k+t) := by rw [pow_add,pow_add]; ring
    _ = _ := by rw [z,e]

def embedFrame (fit : t*(n+1) ≤ d*ell n^2) (ht : t ≤ 2*d) :
    Layout (Frame R d t) (Place n d) :=
  letI := Classical.typeDecidableEq (Frame R d t)
  Layout.ofSchedule (frameRows R d t) (frame_size R fit ht)

def addressCode (n d t : ℕ) :
    Address n d t ≃ Fin (reserved n d * (reservation n (2^n))^t) :=
  (Equiv.prodCongr (Equiv.refl _) finFunctionFinEquiv).trans finProdFinEquiv

def toPlace {A : Type} {u v : ℕ} (a : A ≃ Fin u) (room : u ≤ v) : Layout A (Fin v) :=
  { put := fun x => Fin.castLE room (a x)
    get := fun i => if h : i.val < u then some (a.symm ⟨i.val,h⟩) else none
    read := by
      intro x
      dsimp only [Fin.val_castLE]
      rw [dite_eq_left (a x).isLt]
      exact congrArg some (a.symm_apply_apply x)
    inv := by
      intro i x hx
      split at hx
      · rename_i h
        rw [← Option.some.inj hx]
        exact Fin.ext (congrArg (@Fin.val u) (a.apply_symm_apply ⟨i.val,h⟩))
      · contradiction }

def visible (n d : ℕ) : Layout (Address n d (2*d)) (Place n d) :=
  let a := addressCode n d (2*d)
  have room : reserved n d * (reservation n (2^n))^(2*d) ≤ countSlots n d :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) _)
  toPlace a room

def input (e : Address n d (2*d) ≃ Slice n d t) (u : Frame R d t) : Option (Place n d) :=
  (src R fit u.2).map fun i => (visible n d).put (e.symm (u.1,i))

def output (e : Address n d (2*d) ≃ Slice n d t) (i : Place n d) : Option (Frame R d t) :=
  ((visible n d).get i).bind fun a => (dst R fit (e a).2).map (Prod.mk (e a).1)

def job (hn : 513 ≤ n) (hu : d ≤ n^5) (fit : t*(n+1) ≤ d*ell n^2) (ht : t ≤ 2*d)
    (e : Address n d (2*d) ≃ Slice n d t) :
    Graded R.1 n d 7 (width n) (Schedule.fin (countSlots n d)) :=
  let part := ((segment R hn hu fit).copies (suffixSize R d t)).copies (idle n d t)
  part.stage (embedFrame R fit ht) (frame_nd R d t) (List.nodup_finRange _)
    (input R fit e) (output R fit e)

variable (hn : 513 ≤ n) (hu : d ≤ n^5) (e : Address n d (2*d) ≃ Slice n d t)

theorem job_run (v : Place n d → K R.1) (i : Address n d (2*d)) :
    Layer.run (raw (job R hn hu fit ht e).fs) v ((visible n d).put i) =
    applyBundle R fit (fun j => v ((visible n d).put (e.symm ((e i).1,j)))) (e i).2 := by
  dsimp only [job]
  erw [Graded.action]
  simp only [output,Layout.read,Option.bind_some,applyBundle]
  cases hx : dst R fit (e i).2 with
  | none => rfl
  | some a =>
    simp only [Option.map_some,Option.elim_some]
    change Layer.run (raw (Parallel.repeatSteps _ (Parallel.repeatSteps _ _))) _ (_,_) = _
    erw [Parallel.eval,Parallel.eval]
    congr 1
    funext z
    simp only [input]
    have elim (u : Option (Address n d t)) (f : Address n d t → Place n d) :
        (u.map f).elim 0 v = u.elim 0 (fun j => v (f j)) := by cases u <;> rfl
    exact elim (src R fit (a.1,z)) (fun j => (visible n d).put (e.symm ((e i).1,j)))

theorem job_size :
    let f := job R hn hu fit ht e
    f.fs.length = (execute R t).length + 2 ∧ exponent f.fs = exponent (execute R t) ∧
    budget f.bs = 9*ell n + 2 := by
  dsimp only [job]
  have q := Graded.charges (((segment R hn hu fit).copies (suffixSize R d t)).copies (idle n d t)) (embedFrame R fit ht) (frame_nd R d t) (t:=Schedule.fin (countSlots n d)) (List.nodup_finRange _) (input R fit e) (output R fit e)
  refine q.imp (fun h => ?_) (fun h => ⟨?_,?_⟩)
  · simpa only [Graded.copies,Parallel.repeatSteps,List.length_map,segment] using h
  · simpa only [Graded.copies,Parallel.power,segment] using h.1
  · rw [h.2]
    simp only [Graded.copies,budget,List.map_map,Function.comp_def,Graded.copyBand,segment]
    exact congrArg (· + 2) (grades_valid R t).2.2

theorem job_small (B : ℕ) (h : ∀ f ∈ cleared (execute R t), EdgeBits m B f) :
    (job R hn hu fit ht e).Small B :=
  Graded.Small.stage (Graded.Small.copies (Graded.Small.copies
    (x:=segment R hn hu fit) h _) _) _ _ _ _ _

end
end ThinMatmul.IntegralAlgebra.Initial

