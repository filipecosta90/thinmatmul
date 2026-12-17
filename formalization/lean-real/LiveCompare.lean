import LiveSeries
import RouteSimulates

/-! Comparison on the retained rectangle. A history supplies one
word on each window. The grade, chronological bounds, validity
under other windows, and coefficient lifting are handled here. -/
namespace ThinMatmul.LiveChart
open PackedBranch PackedBranch.Parallel
open IntegralAlgebra
open VectorBranch (On Selected)
open ChainRows.Prefix.Machine
open ReaderPolicy WindowPower
open LiveCap (Site)
open PackedHistory (History)
open MultiTensor (delta)
open scoped Classical
noncomputable section
attribute [local instance] Lean.Grind.Semiring.natCast
variable {n d s I m : ℕ} {hm : 0 < m}
    {V : Dots} {jobs : List Job} {F G : Shapes s}
    {q : Plan s jobs F G} {u : Site n d s jobs V}

abbrev First (I : ℕ) (V : Dots) (F : Shapes s) := On (Flow.rows I V F)
abbrev End (_u : Site n d s jobs V) (I : ℕ) (G : Shapes s) :=
  First I (returned jobs (n^50) V) G

def onRow (I : ℕ) (V : Dots) (F : Shapes s) (x : (config I V F).X) :
    Option (First I V F) :=
  if h : x ∈ Flow.rows I V F then some ⟨x,h⟩ else none

theorem isolated (x : First I V F) :
    Physical.Isolated (Flow.rows I V F) (onRow I V F) x.val x := by
  refine ⟨x.property,dite_eq_left x.property,?_⟩
  intro y hy h
  have eq : onRow I V F y = some (⟨y,hy⟩ : First I V F) := dite_eq_left hy
  exact congrArg Subtype.val (Option.some.inj (eq.symm.trans h))

abbrev Layout (u : Site n d s jobs V) (I : ℕ) (F : Shapes s) :=
  BlockVariance.Tuple u.word × Fin (u.passive I F) ≃ First I u.kept F

abbrev Addresses (u : Site n d s jobs V) (I : ℕ) (F G : Shapes s) :=
  ∀ j : History (jobs.map Job.batch), (Σ _ : Selected 0 j, End u I G) ↪ First I u.kept F

variable (hI : 0 < I) (o : Cut.Order u F) (f : Layout u I F)
  (a : Cut.Script f (jobs.map Job.batch)) (e : Addresses u I F G)

def Recognized : Prop :=
  ∀ p ∈ o.seq, ∀ j (w : Selected 0 j) (y : End u I G),
    let v := a p j
    let x := (f.symm (e j ⟨w,y⟩)).1
    ∃ r, p.2.check (v.code ∘ p.2.past) (p.2.join.symm x) = some r

theorem allowed (m : ℕ) (hI : 0 < I) (recog : Recognized o f a e) (j)
    (w : Selected 0 j) (y : End u I G) :
    WindowData.allowed ((Cut.run m hI o a).map (· j)) (e j ⟨w,y⟩) := by
  intro W hw
  obtain ⟨U,hU,rfl⟩ := List.mem_map.mp hw
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hU
  apply (Live.live_iff _ _).mpr
  change ∃ r, Live.read ((a p j).run m hI) _ = some r
  simp only [Cut.Pass.run,Cut.read,(a p j).eq]
  exact recog p hp j w y

def physical (hm : 0 < m) (hI : 0 < I) (j : History (jobs.map Job.batch))
    (i : First I u.kept F) : First I u.kept F → K hm :=
  (extension hm).h.map ∘ Reset.original (((Cut.run m hI o a).map (· j)).map
    WindowData.reset) (delta i)

theorem model_of_simulation (hI : 0 < I)
    (g : Flow (K hm) s (returned jobs (n^50) V) q u.kept)
    (recog : Recognized o f a e)
    (sim : ∀ j (w : Selected 0 j) (y : End u I G),
      g.Simulates I w.val y.val (onRow I u.kept F)
        (physical o f a hm hI j (e j ⟨w,y⟩))) :
    Space.Model n d (Flow.rows I u.kept F) (Flow.rows I (returned jobs (n^50) V) G)
      (fun w => ((g.compile I).run w).maps.left) := by
  refine model u.hn u.hd (s:=s) (by have := u.narrow; omega) u.short.2 _
    (List.Perm.refl u.word) f e (Cut.run m hI o a) (Cut.timed m hI o a)
    (fun j => ⟨Cut.independent m hI o a j,allowed o f a e m hI recog j⟩) ?_
  intro j w y x
  have ok := allowed o f a e m hI recog j w y
  have legal := WindowData.legal_of_initial _ (Cut.independent m hI o a j)
    (delta (e j ⟨w,y⟩)) (by
      intro i hi
      by_cases he : e j ⟨w,y⟩ = i
      · exact he ▸ ok
      simp [delta,he] at hi)
  have step := congrArg (extension hm).h.map (congrFun (WindowData.compose _ _ legal).symm x)
  refine Eq.trans ?_ (step.trans ((sim j w y).read y.property (isolated x)))
  congr 4
  apply Subsingleton.elim

end
end ThinMatmul.LiveChart
