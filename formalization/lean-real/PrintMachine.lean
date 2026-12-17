import PrintPorts

/-! Execute the marked windows, including both mask instructions. -/
set_option autoImplicit false
set_option maxRecDepth 6400
set_option maxHeartbeats 1100000
set_option cleanup.letToHave false
namespace ThinMatmul.ChainRows.Prefix.Machine.Space
open IntegralAlgebra IntegralLayers WindowPower BudgetTransfer
open ReaderPolicy (WindowData)
open Layer WindowShear BlockVariance.Reader GradedMoments
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m n D C P B Q r h τ : ℕ} {hm : 0 < m} {A T S X Y : Type}
    {s : Schedule S} {u : Limit} {g : T → ℚ}

open MultiTensor (delta)
variable {I : Type} {y : T → ℝ}

def printTape [DecidableEq S] [DecidableEq T] (si : Schedule I) (sx : Schedule X)
    (rows : Schedule (Carrier (h+1) r T))
    (p : Carrier (h+1) r T ↪ S) (dst : X ↪ S)
    (entry : I ↪ Carrier h r T) (out : X → Carrier h r T)
    (z : Ribbon hm (Carrier (h+1) r T) (Machine.width n)) (wide : Machine.width n ≤ Q) :=
  let src := (entry.trans (expand h r)).trans p
  let a := Ribbon.wire hm Q (inputMap si rows p entry src)
  let b := Ribbon.wire hm Q (outputMap sx dst p out)
  b.seq ((rewire rows p z wide).seq a)

theorem runTape [DecidableEq S] [DecidableEq T] (si : Schedule I) (sx : Schedule X)
    (hm : 0 < m) (hn : 2 ≤ n) (ws : WindowData.Windows (E m) n r y)
    (ind : WindowData.independent ws) (entry : I ↪ Carrier h r T)
    (live : ∀ i, WindowData.allowed ws (entry i).2) (out : X → Carrier h r T)
    (p : Carrier (h+1) r T ↪ S) (dst : X ↪ S)
    (rows : Schedule (Carrier (h+1) r T)) (nd : rows.entries.Nodup) (ns : s.entries.Nodup)
    (pos : 0 < τ) (law : ∀ b ∈ (tape h hn ws).bands τ pos, GradeLaw n D C b rows.entries)
    (bits : ∀ f ∈ (tape h hn ws).steps, EdgeBits m B f) (wide : Machine.width n ≤ Q)
    (steps : (6*r+2)*ws.length + moves ws + 2 ≤ u.steps)
    (cap : τ + 16*ws.length + 2 ≤ u.grade)
    (z : Ribbon hm (Carrier (h+1) r T) (Machine.width n))
    (rz : Initial.Replay.Replays z (IntegerTape.graded hm (tape h hn ws) pos law)) :
    let src := (entry.trans (expand h r)).trans p
    let code := printTape si sx rows p dst entry out z wide
    code.Rated n D C B s true u ∧ ∀ j x,
      Layer.run (raw code.fs) (@MultiTensor.delta S (K hm) _ (fun a b => Classical.propDecidable (a = b)) j) (dst x) =
        (locate src j).elim 0 fun i => value hm ws (entry i) (out x) := by
  let fee : Limit := ⟨(6*r+2)*ws.length + moves ws,τ+16*ws.length,0⟩
  let prog := rewire rows p z wide
  obtain ⟨paid,run⟩ := rewire_ok (u:=fee) hm (tape h hn ws) pos law bits wide nd ns p
    (by rw [tape,Reset.depth,List.length_map]; exact le_rfl)
    (by rw [tape,Reset.budget_eq,List.length_map]) z rz
  dsimp only [printTape]
  rw [inputMap_eq,outputMap_eq]
  let src := (entry.trans (expand h r)).trans p
  let f := mask p entry src
  let g' := fun z => (locate dst z).map fun x => p (expand h r (out x))
  let a := Ribbon.wire hm Q f
  let b := Ribbon.wire hm Q g'
  have left : a.Rated n D C B s true wiring := Ribbon.wire_rated _
  have right : b.Rated n D C B s true wiring := Ribbon.wire_rated _
  have c := right.seq (paid.seq left)
  have step : (wiring + (fee + wiring)).steps ≤ u.steps := by
    change 1 + ((6*r+2)*ws.length + moves ws + 1) ≤ u.steps
    omega
  have grade : (wiring + (fee + wiring)).grade ≤ u.grade := by
    change 1 + (τ + 16*ws.length + 1) ≤ u.grade
    omega
  refine ⟨⟨c.depth.trans step,c.power.trans (Nat.zero_le _),c.bits,?_⟩,?_⟩
  · intro e
    obtain ⟨z,hz,hb,cost⟩ := c.grade e
    exact ⟨z,hz,hb,cost.trans grade⟩
  · intro z x
    change Layer.run (raw ((a.fs ++ prog.fs) ++ b.fs)) (@MultiTensor.delta S (K hm) _ (fun a b => Classical.propDecidable (a = b)) z) (dst x) = _
    rw [show raw ((a.fs ++ prog.fs) ++ b.fs) = raw (a.fs ++ prog.fs) ++ raw b.fs from
      List.map_append,Layer.run_append,
      show raw (a.fs ++ prog.fs) = raw a.fs ++ raw prog.fs from List.map_append,Layer.run_append]
    change Layer.run (raw (Graded.wire hm n D C Q s g').fs) _ _ = _
    rw [Graded.wire_eval]
    simp only [g',locate_at,Option.map_some,Option.elim_some]
    exact (run _ _ (at_mask (n:=n) (D:=D) (C:=C) (s:=s) (Q:=Q) (B:=B) hm p entry src z) _).trans (execution hm hn ws ind entry live src z (out x))

end ThinMatmul.ChainRows.Prefix.Machine.Space
