import FineSetup
import BorderPairGuard
import BorderPitch
import GlobalBorderPrescribed
import GroupRefreshScript
import GlobalBorderJobs
import GlobalBorderEarnedSize
import LateRetire

/-! A root operates on copies of the current matrix tensor.
Tracking the degeneration from this tensor lets each output state
choose its own next root before the strips are joined. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
noncomputable section
namespace ThinMatmul.Border.Grow
open Paired
universe u
section
variable {K : Type u} [Field K] {I : Type} {M : Model} {L : Law I} {V : Box}
variable {s F B H t : ℕ} {r : Tensor K} {τ δ A m c : ℝ} {P : I → Tensor K} {o : I → Fin 3}

structure GrowRun (F : ℕ) (τ δ : ℝ) (V : Box) (r : Tensor K) (A m : ℝ) (t : ℕ)
    (M : Model) (L : Law I) (o : I → Fin 3) (P : I → Tensor K) : Prop where
  fine : 4 ≤ F
  low : 0 ≤ τ
  nn : 0 ≤ δ
  priced : 0 ≤ A
  ranked : Deg r (L.U.full P)
  sound : L.Sound F t A m τ δ
  follows : M.Follows F t δ V L o

namespace GrowRun
variable (h : GrowRun F τ δ V r A m t M L o P)
include h
theorem step {w : Wave s I} (R : Tensor K)
    (entry : ∀ i ∈ L.U.keys, Deg (P i) (w.first R i))
    (fit : w.Fits L F H B c)
    (divide : F ∣ H) (S : Fin 3 → Series s) (link : ∀ i ∈ L.U.keys, w.S i = S (o i))
    (tail : ∀ i ∈ L.U.keys, 1 - (δ - (3*((F:ℝ)*B+1)^3)*τ) ≤
      totalWeight ((w.S i).selected (w.keep i)) (w.S i).prob) :
    GrowRun F τ δ V r A m (t+1) (M.next S) (w.next L F H B τ c) Prod.fst (w.last R) :=
  ⟨h.fine,h.low,h.nn,h.priced,
    h.ranked.trans ((Stack.post _ _ _ entry).trans (fit.play R τ)),
    fit.step h.sound h.low h.nn tail,
    h.follows.move fit divide S link h.sound h.low h.nn tail⟩

end GrowRun
end
section
structure GrowFrame {K : Type u} [Field K] {ι : Type}
    (F H B I t : ℕ) (D : Tensor K) (τ δ A c : ℝ) (V v : Box) (R : Tensor K)
    (gs : Chunks) (M : Model) (X : Law ι) (o : ι → Fin 3) : Prop where
  run : GrowRun F τ δ V D A I t M X o (component v o R)
  price : ∀ i ∈ X.U.keys, X.p i = Group.unitCost c (extent v (o i)) (X.U.dots i)
  space : ∀ i ∈ X.U.keys, Space F H B gs (X.U.dots i)

variable {K : Type u} [Field K] {ι : Type}
variable {F H B I t n r q J : ℕ} {D : Tensor K} {τ δ A c : ℝ} {V v : Box} {R : Tensor K}
    {g gs : Chunks} {M : Model} {X : Law ι} {o : ι → Fin 3}
    {L U : Gains} {jobs a : Tail.Jobs} {T : Dyad.Track (Tail.moves a).length}

theorem GrowFrame.step (s : Setup n F H B r I q τ δ L U jobs g)
    (sub : (a,J) ∈ g) (unit : UnitLaw r J a T)
    (last : T.v (Tail.moves a).length = v) (pc : 0 ≤ c) (dt : t ≤ q)
    (f : GrowFrame F H B I t D τ δ A c V (T.v 0) R ((a,J)::gs) M X o) :
    ∃ Y : Law (Grid.Key F B),
      GrowFrame F H B I (t+1) D τ δ A c V v R gs (evolve M (Tail.moves a)) Y Prod.fst := by
  let w : Wave (Tail.moves a).length ι :=
    ⟨fun i => T.run (o i),fun _ => keep J,v,fun _ => last⟩
  have h : w.Fits X F H B c := by
    refine ⟨s.fine,s.height,pc,fun i hi => s.copies dt (f.run.sound.inventory i hi),
      fun i _ => unit.valid.prescribed (o i),?_,?_⟩
    · intro i hi
      change X.p i = Group.unitCost c (extent (T.v 0) (T.out (o i) [])) (X.U.dots i)
      rw [T.begin,f.price i hi]
    intro i hi b hb
    exact ⟨⟨_,s.guard sub unit (f.space i hi) (o i) b hb⟩,
      s.deliver sub unit (f.space i hi) (o i) b hb⟩
  refine ⟨w.next X F H B τ c,?_,fun _ _ => rfl,?_⟩
  · rw [←unit.law M]
    refine f.run.step R ?_ h s.divide T.run (fun _ _ => rfl) ?_
    · intro i _
      change Deg ((physical K (T.v 0) (o i)).prod R)
        ((physical K (T.v 0) (T.out (o i) [])).prod R)
      rw [T.begin]
      exact Deg.refl _
    intro i _
    apply le_trans _ (unit.mass (o i))
    have rate := s.rate _ sub
    dsimp only at rate
    linarith only [rate]
  intro j hj
  obtain ⟨⟨i,b⟩,e,rfl⟩ :=
    (((w.packet X F H B).threshold τ).hit X.U Grid.lengths j).mp hj
  obtain ⟨hi,hb⟩ := (((w.packet X F H B).threshold τ).edge X.U i b).mp e
  rw [Group.paths_eq] at hb
  have used := (List.mem_filter.mp hb).1
  change Space F H B gs (Grid.lengths ((w.packet X F H B).key (i,b)))
  rw [h.read_key i hi b used]
  exact s.costs sub unit (f.space i hi) (o i) b used
end
section
variable {K : Type u} [Field K] {ι : Type}
variable {F H B I t n r q : ℕ} {D : Tensor K} {τ δ A c : ℝ} {V v v' : Box} {R : Tensor K}
    {g gs : Chunks} {M : Model} {X : Law ι} {o : ι → Fin 3}
    {L U L' U' : Gains} {jobs : Tail.Jobs} {ρ C ν : ℝ}

theorem fold (plan : Planned r gs v v')
    (s : Setup n F H B r I q τ δ L U jobs g) (sub : ∀ d ∈ gs, d ∈ g)
    (f : GrowFrame F H B I t D τ δ A c V v R gs M X o)
    (time : t+gs.length ≤ q) (pc : 0 ≤ c) :
    ∃ (κ : Type) (Y : Law κ) (y : κ → Fin 3),
      GrowFrame F H B I (t+gs.length) D τ δ A c V v' R [] (evolve M (code gs)) Y y := by
  induction plan generalizing ι M X o t with
  | nil u =>
    simp only [code,List.flatMap_nil,List.length_nil,Nat.add_zero,evolve_nil]
    exact ⟨ι,X,o,f⟩
  | @cons a J T z z' rest unit last _ ih =>
    simp only [List.length_cons] at time
    obtain ⟨Y,h⟩ := f.step s (sub _ List.mem_cons_self) unit last pc (by omega)
    have next := ih (fun d hd => sub d (List.mem_cons_of_mem _ hd)) h (by omega)
    rw [show code ((a,J)::rest) = Tail.moves a ++ code rest by simp [code],
      evolve_append,List.length_cons,show t + (rest.length+1) = t+1+rest.length by omega]
    exact next

end
end ThinMatmul.Border.Grow
