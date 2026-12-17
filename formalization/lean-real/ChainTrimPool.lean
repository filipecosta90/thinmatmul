import VectorBranchRouting

/-! On the first leg, restriction to complete pooled digits is an
injection at both boundaries. Its pullback vanishes outside the
retained input rectangle. -/
namespace ThinMatmul.PackedBranch
open MultiTensor (delta pick congr_sum)
open MultiState (Shape Config)
open IntegralAlgebra.VectorBranch (On Routing)
open PackedHistory (History)
open ScanCircuit (sumOn)
open scoped Classical
noncomputable section
variable {s H : ℕ} {A B V : Dots} {F G : Shapes s} {jobs : List Job} {pool : Pools}

def trimX (K : Type) [Lean.Grind.CommRing K] (I : ℕ) (F : Shapes s) (fit : Fits B A) :
    On ((config I B F).tensor K).xs ↪ On ((config I A F).tensor K).xs where
  toFun x := ⟨wire (fit 2) (fit 1) id x.val,wire_mem _ _ (π:=id) (F:=F) (G:=F) rfl Shape.x x.property⟩
  inj' x y h := Subtype.ext (Routing.wire_inj (fit 2) (fit 1) (π:=id)
    (by simp [Interpolate.Reorders]) (congrArg Subtype.val h))

section
variable (K : Type) [Lean.Grind.CommRing K] (I : ℕ) (F : Shapes s) (fit : Fits B A)

private theorem trimX_delta (x : On ((config I B F).tensor K).xs)
    (y : ((config I A F).tensor K).X) :
    (trim K I F fit).maps.left x.val y = delta (trimX K I F fit x).val y := by
  simp only [trim,routeRoots,MultiTensor.route,delta]
  exact @ite_cond_congr K _ _ _ _ 1 0 rfl

theorem trimX_pick (x : On ((config I B F).tensor K).xs)
    (f : ((config I A F).tensor K).X → K) :
    sumOn ((config I A F).tensor K).xs (fun j => (trim K I F fit).maps.left x.val j * f j) =
      f (trimX K I F fit x).val := by
  refine Eq.trans ?_ (pick _ (Config.distinct (config I A F)).1 _ (trimX K I F fit x).property f)
  apply congr_sum
  intro j _
  exact congrArg (· * f j) (trimX_delta K I F fit x j)

theorem trimX_on (x : On ((config I B F).tensor K).xs)
    (f : ((config I B F).tensor K).X → K) :
    sumOn ((config I B F).tensor K).xs (fun j =>
      f j * (trim K I F fit).maps.left j (trimX K I F fit x).val) = f x.val := by
  refine Eq.trans ?_ (MultiTerminal.reverse_pick _ (Config.distinct (config I B F)).1
    x.val x.property f)
  apply congr_sum
  intro j hj
  refine (congrArg (f j * ·) (trimX_delta K I F fit ⟨j,hj⟩ _)).trans ?_
  have he : (trimX K I F fit ⟨j,hj⟩).val = (trimX K I F fit x).val ↔ j = x.val :=
    ⟨fun h => congrArg Subtype.val ((trimX K I F fit).injective (Subtype.ext h)),
      fun h => congrArg Subtype.val (congrArg (trimX K I F fit) (Subtype.ext h))⟩
  simp only [delta,he]

theorem trimX_off (x : On ((config I A F).tensor K).xs)
    (miss : ∀ z, trimX K I F fit z ≠ x) (f : ((config I B F).tensor K).X → K) :
    sumOn ((config I B F).tensor K).xs (fun j =>
      f j * (trim K I F fit).maps.left j x.val) = 0 := by
  refine Eq.trans ?_ (Panel.total_zero ((config I B F).tensor K).xs)
  apply congr_sum
  intro j hj
  refine (congrArg (f j * ·) (trimX_delta K I F fit ⟨j,hj⟩ _)).trans ?_
  have ne : (trimX K I F fit ⟨j,hj⟩).val ≠ x.val := fun h => miss _ (Subtype.ext h)
  simp only [delta,ne,↓reduceIte,Lean.Grind.Semiring.mul_zero]

end

namespace Plan
variable (P : Plan s jobs F G) (K : Type) [Lean.Grind.CommRing K] (I : ℕ)

theorem crop_on (V : Dots) (room : Fits (times V (inputs jobs)) A)
    (fit : Fits B (times V (outputs jobs))) (w : History (jobs.map Job.batch))
    (y : On ((config I B G).tensor K).xs) (x : On ((config I (times V (inputs jobs)) F).tensor K).xs) :
    ((P.crop K I V room fit).run w).maps.left y.val (trimX K I F room x).val =
      ((P.tree K I V).run w).maps.left (trimX K I G fit y).val x.val :=
  (trimX_pick K I G fit y (fun z =>
    (((trim K I F room).thenDo ((P.tree K I V).run w)).maps.left z (trimX K I F room x).val))).trans
    (trimX_on K I F room x (((P.tree K I V).run w).maps.left (trimX K I G fit y).val))

theorem crop_off (V : Dots) (room : Fits (times V (inputs jobs)) A)
    (fit : Fits B (times V (outputs jobs))) (w : History (jobs.map Job.batch))
    (y : On ((config I B G).tensor K).xs) (x : On ((config I A F).tensor K).xs)
    (miss : ∀ z, trimX K I F room z ≠ x) :
    ((P.crop K I V room fit).run w).maps.left y.val x.val = 0 :=
  (trimX_pick K I G fit y (fun z =>
    (((trim K I F room).thenDo ((P.tree K I V).run w)).maps.left z x.val))).trans
    (trimX_off K I F room x miss (((P.tree K I V).run w).maps.left (trimX K I G fit y).val))

theorem pool_on (pos : 0 < H) (ok : Pooled jobs H V pool) (w : History (jobs.map Job.batch))
    (y : On ((config I (returned jobs H V) G).tensor K).xs)
    (x : On ((config I (times (carry V pool) (inputs jobs)) F).tensor K).xs) :
    ((P.pool K I pos ok).run w).maps.left y.val (trimX K I F ok.room_exact x).val =
      ((P.tree K I (carry V pool)).run w).maps.left (trimX K I G (ok.fit pos) y).val x.val :=
  P.crop_on K I _ ok.room_exact (ok.fit pos) w y x

theorem pool_off (pos : 0 < H) (ok : Pooled jobs H V pool) (w : History (jobs.map Job.batch))
    (y : On ((config I (returned jobs H V) G).tensor K).xs)
    (x : On ((config I V F).tensor K).xs) (miss : ∀ z, trimX K I F ok.room_exact z ≠ x) :
    ((P.pool K I pos ok).run w).maps.left y.val x.val = 0 :=
  P.crop_off K I _ ok.room_exact (ok.fit pos) w y x miss

end Plan
end
end ThinMatmul.PackedBranch
