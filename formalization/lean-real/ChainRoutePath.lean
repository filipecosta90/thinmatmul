import ChainRouteCoverage
import ThinMatmul.WindowResetPolicy
import ThinMatmul.WindowAddresses

/-! A valid history gives one product over roots. Each root factor is
the finite sum over intermediate physical positions of its split entries. -/
namespace ThinMatmul.BlockVariance.Reader
open Lean.Grind SpareCopies
universe u
variable {K : Type u} [CommRing K] {N : Nat} {l : List (Reader K N)} {a : Reader K N}
local instance (a : Reader K N) : DecidableEq (Sigma (Window.Point a.shape)) := a.eq

def Cursor.fromFin : (l : List (Reader K N)) → (j : Fin l.length) → Cursor (l.get j) l
  | [],j => Fin.elim0 j
  | _::_,⟨0,_⟩ => .here
  | a::l,⟨j+1,h⟩ => .later a (fromFin l ⟨j,Nat.lt_of_succ_lt_succ h⟩)

@[simp] theorem Cursor.index_fromFin (l : List (Reader K N)) (j : Fin l.length) :
    (Cursor.fromFin l j).index = j.val := by
  induction l with
  | nil => exact Fin.elim0 j
  | cons a l ih =>
    cases j using Fin.cases with
    | zero => rfl
    | succ j => exact congrArg Nat.succ (ih j)

private theorem kron_basis {I J : Type} [DecidableEq I] [DecidableEq J]
    [DecidableEq (I × J)] (f : Op K I) (g : Op K J) (hf : Linear f) (hg : Linear g)
    (x y : I × J) : kron f g (Layer.delta x) y =
    f (Layer.delta x.1) y.1 * g (Layer.delta x.2) y.2 := by
  have eq : (fun i => g (fun j => Layer.delta (K:=K) x (i,j)) y.2) =
      SpareCopies.scale (g (Layer.delta x.2) y.2) (Layer.delta x.1) := by
    funext i
    by_cases h : i = x.1
    · subst i
      simp [Layer.delta,Prod.ext_iff,SpareCopies.scale,Semiring.mul_one]
      rfl
    · have miss : (fun j => Layer.delta (K:=K) x (i,j)) = fun _ => 0 := by
        funext j
        simp [Layer.delta,Prod.ext_iff,h]
      rw [miss,hg.zero]
      simp [Layer.delta,SpareCopies.scale,h,Semiring.mul_zero]
  unfold kron
  rw [eq,hf.mul]
  exact CommSemiring.mul_comm ..

theorem Maps.entry (l : List (Reader K N)) [de : DecidableEq (Space l)]
    (f : Maps l) (hf : Maps.IsLinear f) (x y : Space l) :
    Maps.tensor l f (Layer.delta x) y =
      (List.ofFn fun j : Fin l.length =>
        let i := Cursor.fromFin l j
        f i (Layer.delta (i.read x)) (i.read y)).prod := by
  classical
  revert de f x y
  induction l with
  | nil =>
    intro de f hf x y
    have h : x = y := Subsingleton.elim (α:=Unit) x y
    rw [h]
    simp [Maps.tensor,Layer.delta]
  | cons a l ih =>
    intro de f hf x y
    let g : Maps l := Maps.tail (a:=a) f
    have hg : Maps.IsLinear (l:=l) g := fun i => hf (.later a i)
    letI : DecidableEq (Space l) := Classical.typeDecidableEq _
    refine Eq.trans (@kron_basis K _ (Local a) (Space l) a.eq (inferInstanceAs (DecidableEq (Space l))) de (f .here) (Maps.tensor l g) (hf .here) (Maps.tensor_linear _ hg) x y) ?_
    rw [ih g hg]
    rw [List.ofFn_succ,List.prod_cons]
    rfl

end ThinMatmul.BlockVariance.Reader

namespace ThinMatmul.ReaderPolicy.Setup
open Lean.Grind BlockVariance BlockVariance.Reader SpareCopies Panel
universe u
variable {K : Type u} [CommRing K] {N : Nat} {l : List (Reader K N)}
    {a : Reader K N} (s : Setup l) (q : Word l) (i : Cursor a l)
local instance (a : Reader K N) : DecidableEq (Sigma (Window.Point a.shape)) := a.eq

private theorem no_dups {I : Type} [DecidableEq I] (vs : List I) (nd : vs.Nodup) :
    uniq vs = vs := by
  induction vs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨n,m⟩ := List.nodup_cons.mp nd
    rw [uniq,ite_eq_right n,ih m]

def edge (k : Fin a.m) (x y : Local a) : K :=
  (s.select i k q).map (Layer.delta x) y

def path : List (Fin a.m) → Local a → Local a → K
  | [],x,y => Layer.delta x y
  | k::ks,x,y => total a.root.schedule.entries fun z => s.edge q i k z y * path ks x z

def pathSteps (ks : List (Fin a.m)) : List a.Split := ks.map fun k => s.select i k q

theorem path_value (ks : List (Fin a.m)) (x y : Local a) :
    Window.Split.original (s.pathSteps q i ks) (Layer.delta x) y = s.path q i ks x y := by
  induction ks generalizing y with
  | nil => rfl
  | cons j ks ih =>
    let v := Window.Split.original (s.pathSteps q i ks) (Layer.delta x)
    let f := s.select i j q
    have loc : Window.Local f.map y a.root.schedule.entries := by
      intro u v h
      rw [show u = v from funext fun j => h j (a.root.schedule.covers _)]
    have eq := Window.row_sum f.map f.linear y a.root.schedule.entries loc v
    rw [no_dups (I:=Local a) _ a.root_distinct] at eq
    refine eq.symm.trans ?_
    rw [path]
    apply total_congr
    intro z _
    exact congrArg (s.edge q i j z y * ·) (ih z)

theorem byRoot_linear : Maps.IsLinear (l:=l) (s.control.byRoot q) := by
  intro a i
  change Linear (Window.Split.original (s.pathSteps q i (List.finRange a.m)))
  generalize s.pathSteps q i (List.finRange a.m) = ss
  induction ss with
  | nil => exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  | cons g ss ih => exact g.linear.comp ih

def across (x y : Space l) : K :=
  (List.ofFn fun j : Fin l.length =>
    let i := Cursor.fromFin l j
    s.path q i (List.finRange (l.get j).m) (i.read x) (i.read y)).prod

theorem product_value [DecidableEq (Space l)] (x y : Space l) :
    Maps.tensor l (s.control.byRoot q) (Layer.delta x) y = s.across q x y := by
  rw [Maps.entry _ _ (s.byRoot_linear q)]
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext j
  let i := Cursor.fromFin l j
  exact s.path_value q i (List.finRange (l.get j).m) _ _

theorem read_valid [DecidableEq (Space l)] (w : PackedHistory.History s.batches)
    (valid : s.Valid q w) (x y : Space l)
    (input : s.Valid (WindowShear.coordLabels (roots l) x) w) :
    s.control.product s.control.calendar (Layer.delta x) y = s.across q x y := by
  have support : s.Supports w (Layer.delta x) := by
    intro z nz
    have h : z = x := Classical.byContradiction fun ne => nz (ite_eq_right ne)
    exact h.symm ▸ input
  rw [s.history_tensor w q valid _ support,s.product_value]

end ThinMatmul.ReaderPolicy.Setup
