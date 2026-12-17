import ThinMatmul.WindowShearParallel

/-!
# Arbitrary correction sequences on all copies

A step on the complete root tuple can read any other root tuple.
Transport its row to each copy using the physical interleaving of
coordinates and reserved digits. Holding all reserved digits fixed
permits a separate choice of chart for each row.
-/
namespace ThinMatmul.WindowShear
open Lean.Grind ThinMatmul.SpareCopies
open ThinMatmul.Layer (Step Bias Program Wire)
universe u v w
variable {K : Type u} [CommRing K] {A : Type v} [CommRing A] [LE A] {P Q : Nat}

abbrev Coords (l : List (Root K P)) := coords (factors l)
abbrev Address (h : Nat) (l : List (Root K P)) := addresses h (digits (factors l))

variable (h : Nat) (l : List (Root K P))

def liftStep (f : Step K (Coords l) Q) : Step K (Cells h l) Q := fun z =>
  let p := unpack h (factors l) z
  (f p.2).map (position h (factors l) p.1)

variable (fs : List (Step K (Coords l) Q))

def lift : List (Step K (Cells h l) Q) := fs.map (liftStep h l)

theorem lift_length : (lift h l fs).length = fs.length := List.length_map _

theorem lift_row (g : Step K (Cells h l) Q) (hg : g ∈ lift h l fs) :
    ∃ f ∈ fs, ∀ z,
      let p := unpack h (factors l) z
      g z = (f p.2).map (position h (factors l) p.1) := by
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
  exact ⟨f,hf,fun _ => rfl⟩

theorem lift_relations (M R : Coords l → Coords l → Prop)
    (main : ∀ f ∈ fs, ∀ s, M s (f s).main.1)
    (rises : ∀ f ∈ fs, ∀ s e, e ∈ (f s).extra → R s e.1) :
    ∀ g ∈ lift h l fs, ∀ z,
      let p := unpack h (factors l) z
      let m := unpack h (factors l) (g z).main.1
      m.1 = p.1 ∧ M p.2 m.2 ∧
        ∀ e ∈ (g z).extra, (unpack h (factors l) e.1).1 = p.1 ∧
          R p.2 (unpack h (factors l) e.1).2 := by
  intro g hg z
  obtain ⟨f,hf,row⟩ := lift_row h l fs g hg
  dsimp only
  rw [row]
  simp only [Layer.Row.map,unpack_position]
  refine ⟨True.intro,main f hf _,?_⟩
  intro e he
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
  rw [unpack_position]
  exact ⟨rfl,rises _ hf _ i hi⟩

theorem lift_edges (R : Coords l → Coords l → Prop)
    (main : ∀ f ∈ fs, ∀ s, (f s).main.1 = s)
    (rises : ∀ f ∈ fs, ∀ s e, e ∈ (f s).extra → R s e.1) :
    ∀ g ∈ lift h l fs, ∀ z, (g z).main.1 = z ∧
      ∀ e ∈ (g z).extra,
        (unpack h (factors l) e.1).1 = (unpack h (factors l) z).1 ∧
        R (unpack h (factors l) z).2 (unpack h (factors l) e.1).2 := by
  intro g hg z
  have H := lift_relations h l fs (fun x y => y = x) R main rises g hg z
  refine ⟨?_,H.2.2⟩
  obtain ⟨f,hf,row⟩ := lift_row h l fs g hg
  rw [row,Layer.Row.map,main f hf,position_unpack]

theorem lift_grade {G : Type w} [Add G] [OfNat G 1] (grade : Coords l → G)
    (main : ∀ f ∈ fs, ∀ s, grade (f s).main.1 = grade s)
    (rises : ∀ f ∈ fs, ∀ s e, e ∈ (f s).extra → grade e.1 = grade s + 1) :
    let score := fun z => grade (unpack h (factors l) z).2
    ∀ g ∈ lift h l fs, ∀ z, score (g z).main.1 = score z ∧
      ∀ e ∈ (g z).extra, score e.1 = score z + 1 := by
  intro score g hg z
  have H := lift_relations h l fs (fun x y => grade y = grade x)
    (fun x y => grade y = grade x + 1) main rises g hg z
  exact ⟨H.2.1,fun e he => (H.2.2 e he).2⟩

theorem lift_run (v : Vec K (Cells h l)) (j : Address h l) :
    readCopy h (factors l) j (Layer.run (lift h l fs) v) =
      Layer.run fs (readCopy h (factors l) j v) := by
  induction fs generalizing v with
  | nil => rfl
  | cons f fs ih =>
    change readCopy h (factors l) j
      (Layer.run (lift h l fs) (Layer.applyStep (liftStep h l f) v)) =
        Layer.run fs (Layer.applyStep f (readCopy h (factors l) j v))
    rw [ih]
    apply congrArg (Layer.run fs)
    funext s
    change (liftStep h l f (position h (factors l) j s)).eval v = _
    rw [liftStep,unpack_position]
    exact Layer.Row.eval_map _ _ _

section Follow
variable (bias : Bias A) (h : Nat) (l : List (Root K P)) (fs : List (Step K (Coords l) Q))
    (v : Vec K (Cells h l))

theorem lift_follow (j : Address h l) :
    readCopy h (factors l) j (Layer.run (lift h l fs) (execute bias h l v)) =
      Layer.run fs (tensor (factors l) (readCopy h (factors l) j v)) := by
  rw [lift_run,run_active,active_copy]

theorem lift_follow_pad :
    let f := factors l
    let x := Wire.eval (Wire.pads h f) v
    let y := Layer.run (lift (h+1) l fs) (Program.run (blocks bias h l) x)
    (∀ j, readCopy (h+1) f (widen h (digits f) j) y =
      Layer.run fs (tensor f (readCopy h f j v))) ∧
    (∀ j, spare h (digits f) j → readCopy (h+1) f j y = (fun _ => 0)) := by
  obtain ⟨live,unused⟩ := copies bias h l v
  dsimp only
  constructor
  · intro j
    rw [lift_run,live]
  · intro j hj
    rw [lift_run,unused j hj,run_zero]

end Follow
end ThinMatmul.WindowShear
