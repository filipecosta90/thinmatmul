import ChainRouteVisit

/-! The common time slice has one actual visit per selected root
and one identity per other root. A held-X batch has no visits. -/
namespace ThinMatmul.LiveCap.Inventory
open BlockVariance BlockVariance.Reader ReaderResidue ReaderPolicy
open ReaderPolicy.Shared
open PackedHistory (History execute Rank)
open PackedBranch (Job)
noncomputable section
variable {R : Type} [Lean.Grind.CommRing R] {N s t : ℕ} {l : List (Reader R N)}
    {j : Job} {α : PackedBranch.Layout s j} {h : Rank j.batch}
    {a : Reader R N} {S : Setup l} {i : Cursor a l} {q : Word l}
    {v : History S.batches} {k : Fin a.m} {f : Frame ℕ}
    {M M' : Fin s → ℕ} {U U' : Bool → Fin s → ℕ} {x y : Space l}

def Slice.Ledger (z : Slice α h S q t x y) (v : History S.batches) (f : Frame ℕ)
    (M M' : Fin s → ℕ) (U U' : Bool → Fin s → ℕ) :=
  ∀ i, (z.visit i).Ledger v f (M (α.position i)) (M' (α.position i))
    (fun b => U b (α.position i)) (fun b => U' b (α.position i))

theorem idle_exact (valid : S.Valid q v) (clock : S.layout = DyadicBlock.clock l)
    (hit : ideal S.policy v [] t = some f) (skip : ¬f.reads S.leg i.index)
    (prior : S.earlier i v t (i.read y).1) : Idle t S q y i := by
  intro lt
  let k : Fin a.m := ⟨t,lt⟩
  have src : S.source i k q = none := by
    cases h : S.source i k q with
    | none => rfl
    | some g =>
      obtain ⟨atTime,read⟩ := (S.exact_source i k q v valid g).mp h
      rw [clock] at atTime
      have eq : f = g := Option.some.inj (hit.symm.trans atTime)
      exact False.elim (skip (eq.symm ▸ read))
  refine (S.earlier_select i q v valid k _ prior).trans ?_
  simp [Setup.pick,Setup.test,src]

theorem slice_exact (α : PackedBranch.Layout s j) (h : Rank j.batch)
    (valid : S.Valid q v) (orientation : S.other = change S.leg S.policy)
    (clock : S.layout = DyadicBlock.clock l) (leg : S.leg = 0)
    (len : l.length = s) (time : ∀ {a : Reader R N} (_ : Cursor a l), t < a.m)
    (hit : ideal S.policy v [] t = some f) (batch : f.batch = j.batch)
    (roots : f.roots = α.active.roots.map Fin.val)
    (rank : (execute S.policy v)[t]?.getD [] = (α.active.exchange h).map Fin.val)
    (live : 0 ≠ j.batch.held)
    (room : ∀ {a : Reader R N} (i : Cursor a l) (k : Fin a.m),
      S.source i k q = some f → S.Room i k f (S.current i q k.val))
    (inp : S.Image q v t y M U) (out : S.Image q v (t+1) x M' U') :
    ∃ z : Slice α h S q t x y, z.Ledger v f M M' U U' := by
  have vis (p : Fin j.batch.s) :
      let b := α.position p
      let i := occurrence (l:=l) len b
      ∃ z : Visit S q x y t i (PackedBranch.Parallel.Split.bits α.active h p),
        z.Ledger v f (M b) (M' b) (fun a => U a b) (fun a => U' a b) := by
    intro b i
    have e : i.index = b.val := Cursor.index_fromFin l _
    have read : f.reads S.leg i.index := by
      rw [Frame.reads,leg,batch,roots,e]; exact ⟨live,active_mem α p⟩
    let k := (⟨t,time i⟩ : Fin (l.get (Fin.cast len.symm b)).m)
    have tick : S.layout.time i k = k.val := by rw [clock]; rfl
    have localRank : decide (i.index ∈ (execute S.policy v)[t]?.getD []) =
        PackedBranch.Parallel.Split.bits α.active h p := by
      rw [rank,e]; exact marked α h p
    have src := (S.exact_source i k q v valid f).mpr ⟨by rw [tick];exact hit,read⟩
    exact visit_exact valid orientation tick hit read localRank (room i k src)
      (inp i b e) (out i b e)
  refine ⟨⟨len,fun i => (vis i).choose,?_⟩,fun i => (vis i).choose_spec⟩
  intro p
  let b := α.split.pos (.inr p)
  let i := occurrence (l:=l) len b
  have e : i.index = b.val := Cursor.index_fromFin l _
  refine idle_exact valid clock hit ?_ (inp i b e).1
  unfold Frame.reads
  rw [roots,e]
  exact fun h => passive_out α p h.2

end
end ThinMatmul.LiveCap.Inventory
