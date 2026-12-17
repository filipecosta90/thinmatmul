import ChainReset

/-! The register interface for a whole list of residue partitions.
Two grade-zero wires suffice to mask unused and spare coordinates,
and then to return the active rows to their prescribed addresses. -/
namespace ThinMatmul.ChainRows.Prefix
open IntegralAlgebra IntegralLayers WindowPower BudgetTransfer
open scoped Classical
noncomputable section
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m n D C P B Q r h τ : ℕ} {hm : 0 < m} {S T : Type} {s : Schedule S}
  {u : Limit} {full : Schedule T} {g : T → ℝ}
open MultiTensor (delta)
open ReaderPolicy (WindowData)

namespace Machine
variable {I X : Type}

def expand (h r : ℕ) : Carrier h r T ↪ Carrier (h+1) r T where
  toFun x := (SpareCopies.widen h r x.1,x.2)
  inj' := by
    intro x y e
    have eh := congrArg (fun z => Carrier.shrink h r z.1) e
    simp only [Carrier.shrink_live] at eh
    exact Prod.ext (Option.some.inj eh) (congrArg (fun z : Carrier (h+1) r T => z.2) e)

def lower (h r : ℕ) (x : Carrier (h+1) r T) : Option (Carrier h r T) :=
  (Carrier.shrink h r x.1).map fun i => (i,x.2)

def mask (p : Carrier (h+1) r T ↪ S) (entry : I ↪ Carrier h r T) (src : I ↪ S) (z : S) :=
  (((locate p z).bind (lower h r)).bind (locate entry)).map src

def initial (entry : I ↪ Carrier h r T) (src : I ↪ S) (z : S) : Carrier h r T → E m :=
  fun c => (locate src z).elim 0 fun i => delta (entry i) c

theorem at_entry (hm : 0 < m) (entry : I ↪ Carrier h r T) (src : I ↪ S) (z : S)
    (c : Carrier h r T) :
    ((locate entry c).map src).elim (0 : K hm) (delta z) =
      (extension hm).h.map (initial entry src z c) := by
  cases hx : locate src z with
  | none =>
    simp only [initial,hx,Option.elim_none,(extension hm).h.zero]
    cases e : locate entry c with
    | none => rfl
    | some i =>
      have ne : z ≠ src i := fun he => by rw [he,locate_at] at hx; contradiction
      simp [delta,ne]
  | some i =>
    have hi := locate_some _ _ _ hx
    subst z
    by_cases eq : c = entry i
    · subst c
      simp [initial,locate_at,delta,(extension hm).h.one]
    simp only [initial,locate_at,Option.elim_some,delta,ite_eq_right (Ne.symm eq),(extension hm).h.zero]
    cases e : locate entry c with
    | none => rfl
    | some j =>
      have ne : src i ≠ src j := fun h => eq ((locate_some _ _ _ e).symm.trans
        (congrArg entry (src.injective h).symm))
      simp only [Option.map_some,Option.elim_some,delta,ite_eq_right ne]

theorem at_mask (hm : 0 < m) (p : Carrier (h+1) r T ↪ S) (entry : I ↪ Carrier h r T)
    (src : I ↪ S) (z : S) :
    Layer.run (raw (ChainRows.Program.wire hm n D C Q B s true (mask p entry src)).fs)
        (delta z) ∘ p =
      (extension hm).h.map ∘ Carrier.pad h r (initial entry src z) := by
  funext i
  change Layer.run (raw (Graded.wire hm n D C Q s (mask p entry src)).fs) _ (p i) = _
  rw [Graded.wire_eval]
  simp only [mask,locate_at,Option.bind_some,lower,Function.comp_apply,Carrier.pad]
  cases e : Carrier.shrink h r i.1 with
  | none => exact (extension hm).h.zero.symm
  | some j => exact at_entry hm entry src z (j,i.2)

abbrev width (n : ℕ) := n^5*n^192

def tape (h : ℕ) (hn : 2 ≤ n) (ws : WindowData.Windows (E m) n r g) :=
  Reset.sequence Layer.fieldBias h hn (ws.map WindowData.reset)

def moves (ws : WindowData.Windows (E m) n r g) :=
  ((ws.map WindowData.reset).map Reset.moves).sum

def value (hm : 0 < m) (ws : WindowData.Windows (E m) n r g)
    (x y : Carrier h r T) : K hm :=
  (extension hm).h.map (Carrier.copies h r (WindowData.totalMap ws) (delta x) y)

theorem execution (hm : 0 < m) (hn : 2 ≤ n) (ws : WindowData.Windows (E m) n r g)
    (ind : WindowData.independent ws) (entry : I ↪ Carrier h r T)
    (live : ∀ i, WindowData.allowed ws (entry i).2)
    (src : I ↪ S) (z : S) (y : Carrier h r T) :
    (extension hm).h.map (Layer.run (tape h hn ws).steps
      (Carrier.pad h r (initial entry src z)) (expand h r y)) =
    (locate src z).elim 0 fun i => value hm ws (entry i) y := by
  unfold tape
  rw [Reset.run_all]
  change (extension hm).h.map (Carrier.pad h r _ (SpareCopies.widen h r y.1,y.2)) = _
  rw [Carrier.live]
  unfold initial
  cases e : locate src z with
  | none =>
    simp only [Option.elim_none,Carrier.copies,WindowData.zeros,(extension hm).h.zero]
  | some i =>
    simp only [Option.elim_some,value,Carrier.copies]
    rw [WindowData.compose _ _ (WindowData.legal_of_initial _ ind _ ?_)]
    intro j hj
    by_cases eq : entry i = (y.1,j)
    · simpa only [eq] using live i
    simp [delta,eq] at hj

theorem compile (hm : 0 < m) (hn : 2 ≤ n) (ws : WindowData.Windows (E m) n r g)
    (ind : WindowData.independent ws) (entry : I ↪ Carrier h r T)
    (live : ∀ i, WindowData.allowed ws (entry i).2) (out : X → Carrier h r T)
    (p : Carrier (h+1) r T ↪ S) (dst : X ↪ S)
    (rows : Schedule (Carrier (h+1) r T)) (nd : rows.entries.Nodup) (ns : s.entries.Nodup)
    (pos : 0 < τ) (law : ∀ b ∈ (tape h hn ws).bands τ pos, GradeLaw n D C b rows.entries)
    (bits : ∀ f ∈ (tape h hn ws).steps, EdgeBits m B f) (wide : width n ≤ Q)
    (steps : (6*r+2)*ws.length + moves ws + 2 ≤ u.steps)
    (cap : τ + 16*ws.length + 2 ≤ u.grade) :
    ∃ (src : I ↪ S) (code : ChainRows.Program hm n D C Q B s true u), ∀ z x,
      Layer.run (raw code.fs) (delta z) (dst x) =
        (locate src z).elim 0 fun i => value hm ws (entry i) (out x) := by
  let fee : Limit := ⟨(6*r+2)*ws.length + moves ws,τ+16*ws.length,0⟩
  obtain ⟨prog,run⟩ := IntegerTape.compile (u:=fee) hm (tape h hn ws) pos law bits wide nd ns p
    (by rw [tape,Reset.depth,List.length_map]; exact le_rfl)
    (by rw [tape,Reset.budget_eq,List.length_map])
  let src := (entry.trans (expand h r)).trans p
  let f := mask p entry src
  let g' := fun z => (locate dst z).map fun x => p (expand h r (out x))
  let a := ChainRows.Program.wire hm n D C Q B s true f
  let b := ChainRows.Program.wire hm n D C Q B s true g'
  let c := b.seq (prog.seq a)
  have step : (wiring + (fee + wiring)).steps ≤ u.steps := by
    change 1 + ((6*r+2)*ws.length + moves ws + 1) ≤ u.steps
    omega
  have grade : (wiring + (fee + wiring)).grade ≤ u.grade := by
    change 1 + (τ + 16*ws.length + 1) ≤ u.grade
    omega
  refine ⟨src,⟨c.fs,c.depth.trans step,c.power.trans (Nat.zero_le _),c.bits,?_⟩,?_⟩
  · intro e
    obtain ⟨z,hz,cost⟩ := c.grade e
    exact ⟨z,hz,cost.trans grade⟩
  · intro z x
    change Layer.run (raw ((a.fs ++ prog.fs) ++ b.fs)) (delta z) (dst x) = _
    rw [show raw ((a.fs ++ prog.fs) ++ b.fs) = raw (a.fs ++ prog.fs) ++ raw b.fs from
      List.map_append,Layer.run_append,
      show raw (a.fs ++ prog.fs) = raw a.fs ++ raw prog.fs from List.map_append,Layer.run_append]
    change Layer.run (raw (Graded.wire hm n D C Q s g').fs) _ _ = _
    rw [Graded.wire_eval]
    simp only [g',locate_at,Option.map_some,Option.elim_some]
    exact (run _ _ (at_mask hm p entry src z) _).trans (execution hm hn ws ind entry live src z _)

end Machine
end
end ThinMatmul.ChainRows.Prefix
