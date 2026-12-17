import ChainResetPort
import ChainPull
import RootLinear

/-! A residue chart can mix coordinates inside one passive array.
A constant tag on each chart prevents leakage between arrays.
It then suffices to check the window product on individual live
coordinates, with equal passive tags on both ends. -/
namespace ThinMatmul.ChainRows.Prefix
open IntegralAlgebra IntegralLayers WindowPower BudgetTransfer
open scoped Classical
noncomputable section
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m n D C P B Q r h τ : ℕ} {hm : 0 < m} {S T : Type} {s : Schedule S}
  {u : Limit} {full : Schedule T} {g : T → ℝ}
open MultiTensor (delta)
open ReaderPolicy (WindowData)
open VectorBranch (On Selected)
open Panel (total total_congr)
open SingleRun.Spare (reserved)
open ColumnX (padded)
open PackedHistory (History Batch)
variable {A X Y : Type} {l : List Batch} {xs : List X} {ys : List Y}
  {F : History l → Y → X → K hm} {p : A → History l}

namespace Machine

def Preserves {L : Type} (ws : WindowData.Windows (E m) n r g)
    (color : Carrier h r T → L) : Prop :=
  ∀ W ∈ ws, ∀ j x a b, color (j,W.part.put x a) = color (j,W.part.put x b)

theorem support {L : Type} {color : Carrier h r T → L}
    {ws : WindowData.Windows (E m) n r g} (ok : Preserves ws color)
    (v : T → E m) (j : SpareCopies.addresses h r) (a : L)
    (start : ∀ x, v x ≠ 0 → color (j,x) = a) :
    ∀ y, Reset.original (ws.map WindowData.reset) v y ≠ 0 → color (j,y) = a := by
  induction ws generalizing v with
  | nil => exact start
  | cons W ws ih =>
    refine ih (fun U hU => ok U (List.mem_cons_of_mem _ hU)) (W.reset.action v) ?_
    refine W.part.all_slots ?_
    intro x y nz
    by_cases hit : ∃ u, v (W.part.put x u) ≠ 0
    · obtain ⟨u,hu⟩ := hit
      exact (ok W List.mem_cons_self j x y u).trans (start _ hu)
    have empty : v ∘ W.part.put x = (fun _ => 0) :=
      funext fun i => Classical.byContradiction fun ne => hit ⟨i,ne⟩
    have eq := W.restrict v x
    rw [empty,((W.setup x).control.product_linear _).zero] at eq
    exact False.elim (nz (congrFun eq y))

theorem off_block {L : Type} {color : Carrier h r T → L}
    {ws : WindowData.Windows (E m) n r g} (ind : WindowData.independent ws)
    (ok : Preserves ws color) (x y : Carrier h r T)
    (live : WindowData.allowed ws x.2) (ne : color y ≠ color x) :
    value hm ws x y = 0 := by
  let v := fun j => (delta x (y.1,j) : E m)
  have pre : ∀ j, v j ≠ 0 → x = (y.1,j) := by
    intro j nz
    by_contra e
    simp [v,delta,e] at nz
  have h := WindowData.legal_of_initial ws ind v fun j hj => by
    simpa only [pre j hj] using live
  have zero : Reset.original (ws.map WindowData.reset) v y.2 = 0 := by
    by_contra nz
    exact ne (support ok v y.1 (color x) (fun j hj => congrArg color (pre j hj).symm) y.2 nz)
  rw [WindowData.compose _ _ h] at zero
  change (extension hm).h.map (WindowData.totalMap ws v y.2) = _
  rw [zero,(extension hm).h.zero]

theorem superposition (hs : s.entries.Nodup) (fs : StepList hm S P)
    (data : S → K hm) (z : S) :
    Layer.run (raw fs) data z =
      total s.entries (fun j => data j * Layer.run (raw fs) (delta j) z) := by
  let v := fun j i => data j * (delta j i : K hm)
  have e : data = fun i => total s.entries (fun j => v j i) :=
    funext fun i => (MultiTerminal.reverse_pick _ hs i (s.covers i) data).symm
  refine Eq.trans (congrArg (fun w => Layer.run (raw fs) w z) e) ?_
  rw [Initial.run_total _ _ v]
  exact total_congr _ fun _ _ => VectorBranch.scale_run ..

theorem evaluate (hs : s.entries.Nodup) (hy : ys.Nodup)
    (src : Cells (reserved n D) (More p) ys ↪ S)
    (dst : Cells (reserved n D) A xs ↪ S) (fs : StepList hm S P)
    (V : Cells (reserved n D) (More p) ys → Cells (reserved n D) A xs → K hm)
    (test : ∀ i j (w : Selected 0 (p j)) y x, V (i,⟨j,w⟩,y) (i,j,x) = F w.val y.val x.val)
    (disjoint : ∀ a b, (b.1,b.2.1) ≠ (a.1,a.2.1.1) → V a b = 0)
    (unit : ∀ z x, Layer.run (raw fs) (delta z) (dst x) =
      (locate src z).elim 0 fun i => V i x)
    (data : S → K hm) i j (w : Selected 0 (p j)) (v : Y → K hm)
    (load : ∀ (e : Selected 0 (p j)) y, data (src (i,⟨j,e⟩,y)) = one w e (v y.val))
    (x : On xs) :
    Layer.run (raw fs) data (dst (i,j,x)) = total ys (fun y => v y * F w.val y x.val) := by
  let e := fun y : On ys => src (i,⟨j,w⟩,y)
  have inj : Function.Injective e := fun _ _ h => congrArg (fun z => z.2.2) (src.injective h)
  have sum := total_lookup ys.attach s.entries hy.attach hs e inj (fun _ _ => s.covers _)
    data (fun y => F w.val y.val x.val)
  rw [superposition hs,← VectorBranch.attached ys]
  refine Eq.trans ?_ (sum.symm.trans ?_)
  · apply total_congr
    intro z _
    rw [unit]
    split
    · rename_i hit
      have ex : locate src z = some (i,⟨j,w⟩,hit.choose) := (congrArg (locate src)
        hit.choose_spec.2).symm.trans (locate_at _ _)
      rw [ex,Option.elim_some,test]
    · rename_i miss
      cases eq : locate src z with
      | none => rfl
      | some a =>
        obtain ⟨i',⟨j',r⟩,y⟩ := a
        by_cases same : (i,j) = (i',j')
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
          have ne : w ≠ r := fun h => miss ⟨y,List.mem_attach ..,
            by rw [show e y = src (i,⟨j,w⟩,y) from rfl,h]; exact locate_some _ _ _ eq⟩
          rw [← locate_some _ _ _ eq,load,one,ite_eq_right ne,
            Lean.Grind.Semiring.zero_mul,Lean.Grind.Semiring.zero_mul]
        exact congrArg (data z * ·) (disjoint _ _ same)
  · apply total_congr
    intro y _
    simp only [e,load,one,↓reduceIte]

/-- Concrete tests for one block. The spare copies are not counted
as inputs. The two wires for the initial mask and output placement
are included in both charges. -/
def Charts (n D C B : ℕ) (hn : 2 ≤ n) (u : Limit) (xs : List X) (ys : List Y)
    (F : History l → Y → X → K hm) (p : A → History l) : Prop :=
  ∃ (T : Type) (grade : T → ℝ) (r h τ : ℕ) (pos : 0 < τ)
    (ws : WindowData.Windows (E m) n r grade)
    (rows : Schedule (Carrier (h+1) r T))
    (_ : Carrier (h+1) r T ↪ Cells (padded n D) A xs)
    (entry : Cells (reserved n D) (More p) ys ↪ Carrier h r T)
    (out : Cells (reserved n D) A xs → Carrier h r T)
    (color : Carrier h r T → Option (Fin (reserved n D) × A)),
  WindowData.independent ws ∧ rows.entries.Nodup ∧
  (∀ i, WindowData.allowed ws (entry i).2) ∧
  Preserves ws color ∧
  (∀ i, color (entry i) = some (i.1,i.2.1.1)) ∧
  (∀ i, color (out i) = some (i.1,i.2.1)) ∧
  (∀ i j (w : Selected 0 (p j)) y x,
    value hm ws (entry (i,⟨j,w⟩,y)) (out (i,j,x)) = F w.val y.val x.val) ∧
  (∀ b ∈ (tape h hn ws).bands τ pos, GradeLaw n D C b rows.entries) ∧
  (∀ f ∈ (tape h hn ws).steps, EdgeBits m B f) ∧
  (6*r+2)*ws.length + moves ws + 2 ≤ u.steps ∧
  τ + 16*ws.length + 2 ≤ u.grade

theorem parallel (hn : 2 ≤ n) (hs : s.entries.Nodup) (hy : ys.Nodup) (wide : width n ≤ P)
    (build : ∀ (A : Type) (p : A → History l), Nonempty (Cells (padded n D) A xs ↪ S) →
      Charts n D C B hn u xs ys F p) :
    Parallel n D C P B s u xs ys F := by
  intro A p room dst
  obtain ⟨T,g,r,h,τ,pos,ws,rows,fit,entry,out,color,ind,nd,live,still,inputTag,outputTag,
    test,law,bits,steps,cap⟩ := build A p ⟨room⟩
  obtain ⟨src,code,exec⟩ := compile hm hn ws ind entry live out (fit.trans room)
    dst rows nd hs pos law bits wide steps cap
  refine ⟨src,code,evaluate hs hy src dst code.fs
    (fun a b => value hm ws (entry a) (out b)) test ?_ exec⟩
  intro a b ne
  apply off_block ind still _ _ (live a)
  rw [outputTag,inputTag]
  exact fun e => ne (Option.some.inj e)

end Machine
end
end ThinMatmul.ChainRows.Prefix

