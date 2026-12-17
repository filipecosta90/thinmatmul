import LiveHistory

/-! The final address needs to be injective only at fixed history.
Decoding the successive windows separates different histories. -/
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

open Cut
variable {o : Cut.Order u F} {f : Layout u I F}

structure Placement (o : Cut.Order u F) (f : Layout u I F) (G : Shapes s) where
  log : ∀ j, Log o j
  put : ∀ j, Selected 0 j → End u I G ↪ First I u.kept F
  reads : ∀ j w y, (log j).Reads w (f.symm (put j w y)).1
  chart : ∀ (p : Piece u F) (_ : History (jobs.map Job.batch)), p.2.Axis f
  order : ∀ p j, (chart p j).pair = p.2.join

namespace Placement
variable (B : Placement o f G)

def address : Addresses u I F G := fun j =>
  ⟨fun x => B.put j x.1 x.2, by
    rintro ⟨w,y⟩ ⟨w',y'⟩ (e : B.put j w y = B.put j w' y')
    have h := B.reads j w y
    rw [e] at h
    have g := (B.log j).same h (B.reads j w' y')
    subst w'
    rw [(B.put j w).injective e]⟩

def script : Cut.Script f (jobs.map Job.batch) :=
  fun p j => ⟨B.chart p j,B.order p j,(B.log j).choose p⟩

theorem recognized : Recognized o f B.script B.address := by
  intro p hp j w y
  refine ⟨(B.log j).got p w,?_⟩
  have a := (B.log j).choice p hp (B.reads j w y)
  unfold Log.prev at a
  change p.2.check ((B.log j).choose p ∘ p.2.past)
    (p.2.join.symm (f.symm (B.put j w y)).1) = _
  rw [Cut.check,Function.comp_apply,a]
  exact B.reads j w y p hp

theorem sufficient (hI : 0 < I)
    (g : Flow (K hm) s (returned jobs (n^50) V) q u.kept)
    (sim : ∀ j (w : Selected 0 j) (y : End u I G),
      g.Simulates I w.val y.val (onRow I u.kept F)
        (physical o f B.script hm hI j (B.put j w y))) :
    Matches hI o g :=
  ⟨f,B.script,B.address,B.recognized,sim⟩

end Placement
end
end ThinMatmul.LiveChart
