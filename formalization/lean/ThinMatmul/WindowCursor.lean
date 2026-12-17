import ThinMatmul.WindowMulti

/-!
# One occurrence of a root

A root may be repeated. The cursor addresses an occurrence. Label
replacement and coordinate replacement are separate operations.
-/
namespace ThinMatmul.BlockVariance.Reader
open Lean.Grind WindowShear
universe u
variable {K : Type u} [CommRing K] {N : Nat} {a b : Reader K N} {l : List (Reader K N)}

inductive Cursor (a : Reader K N) : List (Reader K N) → Type (max 1 u) where
  | here {l : List (Reader K N)} : Cursor a (a::l)
  | later {l : List (Reader K N)} (b : Reader K N) (i : Cursor a l) : Cursor a (b::l)

abbrev Word (l : List (Reader K N)) := Labels (roots l)
abbrev Space (l : List (Reader K N)) := Coords (roots l)
abbrev Local (a : Reader K N) := Sigma (Window.Point a.shape)
abbrev Split (a : Reader K N) := @Window.Split K _ N a.m a.D a.shape a.eq

namespace Cursor

def index : {l : List (Reader K N)} → Cursor a l → Nat
  | _,.here => 0
  | _,.later _ i => i.index + 1

def site : {l : List (Reader K N)} → Cursor a l → Site a.root (roots l)
  | _,.here => .here
  | _,.later b i => .later b.root i.site

def label : {l : List (Reader K N)} → Cursor a l → Word l → a.D.Labels
  | _,.here,q => q.1
  | _,.later _ i,q => i.label q.2

def replace : {l : List (Reader K N)} → Cursor a l → Word l → a.D.Labels → Word l
  | _,.here,q,x => (x,q.2)
  | _,.later _ i,q,x => (q.1,i.replace q.2 x)

def read : {l : List (Reader K N)} → Cursor a l → Space l → Local a
  | _,.here,z => z.1
  | _,.later _ i,z => i.read z.2

def put : {l : List (Reader K N)} → Cursor a l → Space l → Local a → Space l
  | _,.here,z,x => (x,z.2)
  | _,.later _ i,z,x => (z.1,i.put z.2 x)

variable (i : Cursor a l)

def Agrees (k : Fin a.m) (q : Word l) (x : a.D.Labels) :=
  ∀ j, j ≠ k → x j = i.label q j

instance (k : Fin a.m) (q : Word l) (x : a.D.Labels) : Decidable (i.Agrees k q x) := by
  unfold Agrees
  infer_instance

@[simp] theorem label_replace (q : Word l) (x : a.D.Labels) :
    i.label (i.replace q x) = x := by
  induction i with
  | here => rfl
  | later b i ih => exact ih q.2

@[simp] theorem replace_label (q : Word l) : i.replace q (i.label q) = q := by
  induction i with
  | here => rfl
  | later b i ih => exact congrArg (fun y => (q.1,y)) (ih q.2)

@[simp] theorem read_put (z : Space l) (x : Local a) : i.read (i.put z x) = x := by
  induction i with
  | here => rfl
  | later b i ih => exact ih z.2

@[simp] theorem put_read (z : Space l) : i.put z (i.read z) = z := by
  induction i with
  | here => rfl
  | later b i ih => exact congrArg (fun y => (z.1,y)) (ih z.2)

@[simp] theorem put_put (z : Space l) (x y : Local a) : i.put (i.put z x) y = i.put z y := by
  induction i with
  | here => rfl
  | later b i ih => exact congrArg (fun r => (z.1,r)) (ih z.2)

theorem read_label (z : Space l) : (i.read z).1 = i.label (coordLabels (roots l) z) := by
  induction i with
  | here => rfl
  | later b i ih => exact ih z.2

theorem put_label (z : Space l) (x : Local a) :
    coordLabels (roots l) (i.put z x) = i.replace (coordLabels (roots l) z) x.1 := by
  induction i with
  | here => rfl
  | later b i ih => exact congrArg (fun y => (z.1.1,y)) (ih z.2)

theorem changed (q : Word l) (k : Fin a.m) (x : a.D.Labels)
    (e : x ∈ a.D.near k (i.label q)) : Changes l q (i.replace q x) := by
  induction i with
  | here => exact .here _ _ _ _ q.2 k e
  | later b i ih => exact .later b _ q.1 _ _ (ih q.2 e)

end Cursor
end ThinMatmul.BlockVariance.Reader
