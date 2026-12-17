import ChainStage

/-! Reassemble all coefficient rows including the discarded remainder
of the copy quotient and the excess of the common reservation. -/
namespace ThinMatmul.ChainRows
open IntegralAlgebra
open IntegralLayers (raw)
open PackedRestriction (Slot Dimensions Wire wires)
open PackedReserve (Within embed wires_all)
open MultiTensor (mem_pair)
open MultiState (Coord schedule)
open PackedBranch (allocate allocate_mem label_eq)
open PackedDigit (cross)
open Panel (total total_congr)
open IntegralAlgebra.BodyColumns (Grid)
open scoped Classical
noncomputable section
variable {m n D C P B H d b c I u v t : ℕ} {hm : 0 < m}
  {S Y J : Type} {ys : List Y} {js : List J} {s : Schedule S}
  {matrix : Bool} {w w' : Limit} {A L M R : Dimensions} {cap : Within d M R}
  {side : Fin 3} {f : Slot → Wire M d → K hm} {a : Fin t → ℕ}

def subarray [DecidableEq (J × Wire R d)] (js : List J)
    (p : Ports H (schedule I u v a) S) :
    BlockAddr H (schedule (I/(cross js (wires R d)).length) u v a) js R d ↪ S where
  toFun z := p (z.1,⟨allocate I (cross js (wires R d)) (z.2.1.val,z.2.2.1.val,z.2.2.2),
    allocate_mem _ _ _ _ (mem_pair z.2.1.2 (mem_pair z.2.2.1.2 (wires_all ..)))⟩)
  inj' := by
    rintro ⟨i,⟨x,hx⟩,⟨j,hj⟩,z⟩ ⟨i',⟨x',hx'⟩,⟨j',hj'⟩,z'⟩ e
    have he := p.injective e
    have eq := congrArg (fun y => y.2.1) he
    simp only [allocate,Prod.ext_iff,label_eq I (cross js (wires R d)) _ _ (j,z) (j',z')
      (mem_pair hj (wires_all ..)) (mem_pair hj' (wires_all ..))] at eq
    have hi : i = i' := congrArg Prod.fst he
    exact Prod.ext hi (Prod.ext (Subtype.ext (Prod.ext eq.1.1 (Prod.ext eq.2.1 (Prod.ext eq.2.2.1 eq.2.2.2))))
      (Prod.ext (Subtype.ext eq.1.2.1) (Prod.ext eq.1.2.2.1 (Prod.ext eq.1.2.2.2.1 eq.1.2.2.2.2))))

theorem assemble [DecidableEq (J × Wire R d)]
    (p : Ports H (schedule I u v a) S) (q : Ports H ys S)
    (grid : Grid hm c b d A L M R cap side f)
    (stage : Coord (I/(cross js (wires R d)).length) u v t → J → (Y → K hm) → Slot → K hm)
    (coef : Y → Coord I u v t → K hm)
    (load : ∀ x ∈ schedule (I/(cross js (wires R d)).length) u v a,
      ∀ j ∈ js, ∀ z : Wire M d, ∀ data : Y → K hm,
      Layer.run (raw grid.fs) (grid.load (stage x j data)) (embed cap z) =
      total ys (fun y => coef y (allocate I (cross js (wires R d)) (x,j,embed cap z)) * data y))
    (zero : ∀ y ∈ ys, ∀ x,
      (∀ h ∈ schedule (I/(cross js (wires R d)).length) u v a, ∀ j ∈ js, ∀ z : Wire M d,
        allocate I (cross js (wires R d)) (h,j,embed cap z) ≠ x) → coef y x = 0)
    (first : Stages n D C P B s matrix w (subarray js p) q grid stage)
    (second : Columns n D C P B s matrix w' (subarray js p) grid) :
    Realizes n D C P B s matrix (wiring+(w'+w)) p q coef := by
  obtain ⟨F,hF⟩ := first
  obtain ⟨G,hG⟩ := second
  let Active := fun x : Coord I u v t =>
    ∃ h ∈ schedule (I/(cross js (wires R d)).length) u v a, ∃ j ∈ js, ∃ z : Wire M d,
        allocate I (cross js (wires R d)) (h,j,embed cap z) = x
  let line := fun z => (locate p z).bind (fun y => if Active y.2.1 then some z else none)
  let W := Program.wire hm n D C P B s matrix line
  refine ⟨W.seq (G.seq F),?_⟩
  intro v data hv i x hx
  change Layer.run (raw ((F.fs ++ G.fs) ++ (Graded.wire hm n D C P s line).fs)) v _ = _
  rw [show raw ((F.fs ++ G.fs) ++ (Graded.wire hm n D C P s line).fs) =
      raw (F.fs ++ G.fs) ++ raw (Graded.wire hm n D C P s line).fs from List.map_append,
    Layer.run_append,Graded.wire_eval]
  simp only [line,atPort,locate_at,Option.bind_some]
  split
  · rename_i act
    obtain ⟨h,hh,j,hj,z,rfl⟩ := act
    change Layer.run (raw (F.fs ++ G.fs)) v (subarray js p (i,⟨h,hh⟩,⟨j,hj⟩,embed cap z)) = _
    rw [show raw (F.fs ++ G.fs) = raw F.fs ++ raw G.fs from List.map_append,Layer.run_append,
      hG _ i ⟨h,hh⟩ ⟨j,hj⟩ (stage h j (data i)) (hF v data hv i ⟨h,hh⟩ ⟨j,hj⟩), load h hh j hj]
    exact total_congr _ (fun _ _ => Lean.Grind.CommSemiring.mul_comm ..)
  · rename_i no
    refine Eq.trans (Panel.total_zero ys).symm ?_
    apply total_congr
    intro y hy
    rw [zero y hy x (fun h hh j hj z e => no ⟨h,hh,j,hj,z,e⟩), Lean.Grind.Semiring.mul_zero]

end
end ThinMatmul.ChainRows
