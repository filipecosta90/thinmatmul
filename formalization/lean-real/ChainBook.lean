import ChainRows

/-! Input and output addressing for a chain. A true copy is separated
into a spare copy and an active copy. At the other end a slot may
either request a scheduled coordinate or the constant zero. -/
namespace ThinMatmul.ChainRows
open IntegralAlgebra (K Graded extension)
open MultiTensor (delta)
open PackedFourier (apart)
open GroupedRect.Combine (blocks blocks_nd)
open StoppedList (Input)
open IntegralLayers (raw)
noncomputable section
variable {H I J a b m n d C P B : ℕ} {S X : Type} {hm : 0 < m} {w : Limit}
  {s : Schedule S} {matrix : Bool} {xs : List X}

theorem apart_inj (le : I ≤ H*J) :
    Function.Injective (fun i : Input I a b => apart le i) := by
  intro i j e
  have m := (MultiTerminal.split_iff (Fin.castLE le i.1) (Fin.castLE le j.1)).mpr
    ⟨congrArg Prod.fst e,congrArg (fun z => z.2.1) e⟩
  exact Prod.ext (Fin.ext (congrArg (Fin.val (n:=H*J)) m)) (congrArg (fun z => z.2.2) e)

def entry (le : I ≤ H*J) (q : Ports H (blocks J a b).entries S) : Input I a b ↪ S where
  toFun i := atPort q (apart le i).1 (apart le i).2 ((blocks J a b).covers _)
  inj' _ _ e := apart_inj le (congrArg (fun z => (z.1,z.2.1)) (q.injective e))

abbrev Request (H : ℕ) (xs : List X) (S : Type) := S → Option (Fin H × {x // x ∈ xs})

def fetch (le : I ≤ H*J) (f : Input J a b → X → K hm)
    (u : Request H xs S) (i : Input I a b) (s : S) : K hm :=
  (u s).elim 0 fun z => if (apart le i).1 = z.1 then f (apart le i).2 z.2.1 else 0

theorem prepare [DecidableEq S] (le : I ≤ H*J) (q : Ports H (blocks J a b).entries S)
    (src : Input I a b ↪ S) (i : Input I a b) (j : Fin H) (y : Input J a b)
    (hy : y ∈ (blocks J a b).entries) :
    ((locate (entry le q) (atPort q j y hy)).map src).elim 0 (delta (src i) : S → K hm) =
      if (apart le i).1 = j then delta (apart le i).2 y else 0 := by
  have eq : entry le q i = atPort q j y hy ↔ (apart le i).1 = j ∧ (apart le i).2 = y := by
    simp only [entry,atPort,Function.Embedding.coeFn_mk,q.injective.eq_iff,Prod.mk.injEq,
      Subtype.mk.injEq]
  by_cases hit : entry le q i = atPort q j y hy
  · rw [← hit,locate_at]
    simp only [delta,(eq.mp hit).1,(eq.mp hit).2,ite_true,Option.map_some,Option.elim_some]
  · have miss : (if (apart le i).1 = j then (delta (apart le i).2 y : K hm) else 0) = 0 := by
      split
      · rename_i e
        exact ite_eq_right (fun h => hit (eq.mpr ⟨e,h⟩))
      · rfl
    rw [miss]
    cases h : locate (entry le q) (atPort q j y hy) with
    | none => rfl
    | some l =>
      have ne : src i ≠ src l := fun e => hit ((congrArg (entry le q) (src.injective e)).trans
        (locate_some _ _ _ h))
      exact ite_eq_right ne

theorem Realizes.book [DecidableEq S] (le : I ≤ H*J)
    {p : Ports H xs S} {q : Ports H (blocks J a b).entries S}
    {f : Input J a b → X → K hm}
    (h : Realizes n d C P B s matrix w p q f)
    (src : Input I a b ↪ S) (u : Request H xs S) :
    ∃ t : Program hm n d C P B s matrix (wiring + (w + wiring)),
      ∀ i, Layer.run (raw t.fs) (delta (src i)) = fetch le f u i := by
  obtain ⟨t,run⟩ := h
  let first := fun z => (locate (entry le q) z).map src
  let last := fun z => (u z).map p
  let wire := Program.wire hm n d C P B s matrix
  refine ⟨(wire last).seq (t.seq (wire first)),?_⟩
  intro i
  let v := Layer.run (raw (wire first).fs) (delta (src i))
  have hv := run.onCopy blocks_nd v (apart le i).1 (apart le i).2 ((blocks J a b).covers _) (by
    intro j y hy
    exact (Graded.wire_eval (n:=n) (d:=d) (s:=s) (C:=C) first _ _).trans (prepare le q src i j y hy))
  funext z
  change Layer.run (raw (((wire first).fs ++ t.fs) ++ (wire last).fs)) _ z = _
  simp only [raw,List.map_append,Layer.run_append]
  change Layer.run (raw (Graded.wire hm n d C P s last).fs) (Layer.run (raw t.fs) v) z = _
  rw [Graded.wire_eval]
  unfold fetch last
  cases u z with
  | none => rfl
  | some l => exact hv _ _ l.2.2

end
end ThinMatmul.ChainRows
