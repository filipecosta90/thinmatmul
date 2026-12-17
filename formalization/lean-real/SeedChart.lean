import SeedGrades
import SeedRead

/-! From a physical layout, a list of chart scripts and the addresses
of the children to the actual retained matrices, including edge bounds. -/
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 6400
namespace ThinMatmul.LiveChart
open PackedBranch PackedBranch.Parallel
open IntegralAlgebra
open VectorBranch (On Selected)
open ChainRows.Prefix.Machine
open ReaderPolicy WindowPower
open LiveCap (Site)
open PackedHistory (History)
open MultiTensor (delta)
open Initial (radius)
open BlockVariance (parts)
open Population (ell)
open scoped Classical
attribute [local instance] Lean.Grind.Semiring.natCast
variable {n d s I m : ℕ} {hm : 0 < m}
    {V : Dots} {jobs : List Job} {F G : Shapes s}
    {q : Plan s jobs F G} {u : Site n d s jobs V}

structure Scripted (u : Site n d s jobs V) (I : ℕ) (F G : Shapes s) where
  o : Cut.Order u F
  f : Layout u I F
  a : Cut.Script f (jobs.map Job.batch)
  e : Addresses u I F G
  recog : Recognized o f a e

def Scripted.Correct (x : Scripted u I F G) (hI : 0 < I)
    (g : Flow (K hm) s (returned jobs (n^50) V) q u.kept) : Prop :=
  ∀ j (w : Selected 0 j) (y : End u I G),
    g.Simulates I w.val y.val (onRow I u.kept F)
      (physical x.o x.f x.a hm hI j (x.e j ⟨w,y⟩))

def buildChart (o : Cut.Order u F) (f : Layout u I F)
    (a : Cut.Script f (jobs.map Job.batch)) (e : Addresses u I F G)
    (hI : 0 < I)
    (g : Flow (K hm) s (returned jobs (n^50) V) q u.kept)
    (recog : Recognized o f a e)
    (sim : ∀ j (w : Selected 0 j) (y : End u I G),
      g.Simulates I w.val y.val (onRow I u.kept F)
        (physical o f a hm hI j (e j ⟨w,y⟩))) :
    Space.Trimmed n d (Flow.rows I V F) (Flow.rows I (returned jobs (n^50) V) G)
      (fun w => ((g.widen u.fits I).run w).maps.left) := by
  let gr := grades u.hn u.hd (s:=s) (by have := u.narrow; omega) u.short.2
    (radius n+1) (Schedule.fin (u.passive I F)) (List.nodup_finRange _)
    (List.Perm.refl u.word) f
  have hs : s ≤ 4*d := by have := u.narrow; omega
  letI : DecidableEq (MultiState.Coord I (u.kept 2) (u.kept 1) s) := inferInstance
  refine ⟨MultiState.Coord I (u.kept 2) (u.kept 1) s,Flow.rows I u.kept F,trimX (K hm) I F u.fits,?_,g.widen_off u.fits I⟩
  refine ⟨s,points f,gr.val,e,Cut.entries m hI o a,hs,reserve_room u.hn hs,gr.property.1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have h : (fun x : Carrier (radius n+1) s (First I u.kept F) => (points f x.2 : ℝ)) =
        grade f ∘ Prod.snd := by funext x; exact congrFun (points_real f) x.2
    rw [h]; exact gr.property.2
  · rw [Cut.entries,List.length_map,← show (o.seq.map Sigma.fst).length = o.seq.length from List.length_map _,o.cover]
    exact windows u.short.2
  · intro w hw i j
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hw
    exact (p.2.piece m (a p i).axis hI _).duration.trans
      (p.2.piece m (a p j).axis hI _).duration.symm
  · intro w hw j
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hw
    have mem : p.1 ∈ parts (ell n) u.chunk := by rw [← o.cover]; exact List.mem_map_of_mem hp
    exact (p.2.piece m (a p j).axis hI _).duration.le.trans (duration u.hn u.hd hs _
      (BlockVariance.parts_short (Population.ell_pos _) _ _ mem))
  · exact fun W _ j x => Edge.SplitHeight.selected u.hn ((W j).setup x)
  · intro j
    have h := Cut.independent m hI o a j
    rw [Cut.entries,List.map_map]
    rw [Cut.run,List.map_map] at h
    exact (Cut.separate m hI a j _).mpr h
  · intro j w y
    have h := allowed o f a e m hI recog j w y
    rw [Cut.entries,List.map_map]
    rw [Cut.run,List.map_map] at h
    exact (Cut.allow m hI a j _ _).mpr h
  intro j w y x
  erw [Space.slice_eq,g.widen_at,Cut.entries,List.map_map]
  have eq := Cut.total m hI a j o.seq
  have run : WindowData.totalMap ((Cut.entries m hI o a).map fun r => Space.realWindow (r j)) =
      WindowData.totalMap ((Cut.run m hI o a).map (· j)) := by
    rw [Cut.entries,List.map_map,Cut.run,List.map_map]
    exact eq
  rw [Cut.entries,List.map_map] at run
  rw [run]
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
end ThinMatmul.LiveChart
