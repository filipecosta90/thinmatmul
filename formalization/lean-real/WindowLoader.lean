import WindowChannel
import WindowStages
set_option autoImplicit false
set_option cleanup.letToHave false
set_option maxHeartbeats 920000
namespace ThinMatmul.IntegralAlgebra.Recover
open VectorBranch
open IntegralLayers (raw cleared exponent)
open PackedHistory (Batch History all)
open PackedRestriction (Slot Dot Tag Row Dimensions insertRow)
open PackedReserve (Within)
open MultiState (Coord schedule schedule_nd)
open ChainRows (Stages BlockAddr Ports atPort Limit locate locate_at take_mem insert_eq insert_bit)
open BodyColumns (Grid)
open BodyColumns.Action (pad pad_image extend extend_bits extend_run)
open Panel (total)

variable {m P B n D H d C t k c base : ℕ} {hm : 0 < m} {a : Fin 3} {l : List Batch}
    {S X Y Z I : Type} {xs : List X} {ys : List Y} {zs : List Z} {s : Schedule S} {w : Limit}

variable {A L M R : Dimensions} {cap : Within t M R}
    {f : Slot → PackedRestriction.Wire M t → K hm} {J : Type} {js : List J}

@[macro_inline] def on_grid [DecidableEq S] (dst : BlockAddr H xs js R t ↪ S) (q : Ports H zs S)
    (grid : Grid hm c k t A L M R cap a f)
    (stage : X → J → (Z → K hm) → Slot → K hm)
    (g : ∀ j ∈ js, ∀ z, Loader hm P B d xs zs
      (fun x data => grid.load (stage x j data) z)) (budget : 1+d ≤ w.steps) :
    ChainRows.Runs n D C P B s w dst q grid stage := by
  let U := Fin H × On js × PackedRestriction.Wire R t
  let put : (Σ _ : U, On xs) ↪ S :=
    ⟨fun r => dst (r.1.1,r.2,r.1.2),by
      rintro ⟨⟨i,j⟩,x⟩ ⟨⟨i',j'⟩,x'⟩ e
      obtain ⟨rfl,h⟩ := Prod.mk.inj (dst.injective e)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      rfl⟩
  let items := PackedDigit.cross (List.finRange H) (PackedDigit.cross js.attach (PackedRestriction.wires R t))
  have cover : ∀ i : U, i ∈ items := fun i => MultiTensor.mem_pair (List.mem_finRange i.1)
    (MultiTensor.mem_pair (List.mem_attach _ _) (PackedReserve.wires_all ..))
  let a := Loader.channels (n:=n) (D:=D) (C:=C) (s:=s) (act:=fun (i : U) (x : X) (data : Z → K hm) => grid.load (stage x i.2.1.val data) i.2.2) items cover
    put (fun i z => q (i.1,z))
    (fun i => g i.2.1.val i.2.1.property i.2.2) budget
  obtain ⟨code,run⟩ := a
  refine ⟨code,?_⟩
  intro v data hv i x j z
  exact run v (fun r => data r.1) (fun r y => hv r.1 y.val y.property) (i,j,z) x

@[macro_inline] def Reading.loader [DecidableEq X] [DecidableEq (PackedRestriction.Wire R t)] {F : History l → Y → X → K hm}
    (g : Reading P B a xs ys F) (hb : 4 ≤ base) (nd : zs.Nodup)
    (grid : Grid hm c k t (PackedRestriction.sizes base l) L M R cap a f)
    (point : Slot → PackedRestriction.Wire R t) (at_grid : ∀ u, point u = grid.place u)
    (enough : PackedRestriction.Wide base l t)
    (take : Z → History l × Y × Dot) (mem : ∀ z ∈ zs, (take z).2.1 ∈ ys)
    (ret : ∀ z, (take z).2.2 ∈ PackedRestriction.returning t L a)
    (eq : ∀ j : Tag l × Slot, ∀ u v,
      (insertRow base a (take u).1 (take u).2.2 j : K hm) ≠ 0 →
      (insertRow base a (take v).1 (take v).2.2 j : K hm) ≠ 0 →
      PackedHistory.numbers base PackedHistory.empty (take u).1 a =
        PackedHistory.numbers base PackedHistory.empty (take v).1 a ∧
      ((take u).1 = (take v).1 → (take u).2.1 = (take v).2.1 → u = v))
    (j : Tag l) (z : PackedRestriction.Wire R t) :
    Loader hm P B (depth l) xs zs (fun x data => grid.load
      (Body.staged base a j zs take (fun h y => F h y x) data) z) := by
  have bit (y) : (fun y => grid.load (fun v => insertRow base a (take y).1 (take y).2.2 (j,v)) z) y = 0 ∨ (fun y => grid.load (fun v => insertRow base a (take y).1 (take y).2.2 (j,v)) z) y = 1 := by
    unfold BodyColumns.Grid.load
    split
    · exact insert_bit ..
    · exact .inl rfl
  have same (u v) (hu : (fun y => grid.load (fun v => insertRow base a (take y).1 (take y).2.2 (j,v)) z) u ≠ 0) (hv : (fun y => grid.load (fun v => insertRow base a (take y).1 (take y).2.2 (j,v)) z) v ≠ 0) :
      PackedHistory.numbers base PackedHistory.empty (take u).1 a =
        PackedHistory.numbers base PackedHistory.empty (take v).1 a ∧
      ((take u).1 = (take v).1 → (take u).2.1 = (take v).2.1 → u = v) := by
    simp only [BodyColumns.Grid.load] at hu hv
    split at hu
    · rename_i h
      rw [dite_eq_left h] at hv
      exact eq (j,h.choose) u v hu hv
    · contradiction
  let test := fun u => detect hm base a point (take u).1 (take u).2.2 j z
  let value : Z → K hm := fun u => if test u then 1 else 0
  have precise : ∀ u, test u = true ↔ (fun y => grid.load (fun v => insertRow base a (take y).1 (take y).2.2 (j,v)) z) u ≠ 0 :=
    fun u => detect_ok grid point at_grid hb enough _ _ (ret u) j z
  have equals : value = (fun y => grid.load (fun v => insertRow base a (take y).1 (take y).2.2 (j,v)) z) := by
    classical
    funext u
    unfold value
    rw [if_congr (precise u) rfl rfl]
    split
    next e => exact ((bit u).resolve_left e).symm
    next e => exact (not_ne_iff.mp e).symm
  let h := g.masked hb nd (fun z => (take z).1) (fun z => (take z).2.1) mem value
    (by rw [equals]; exact bit) test (by rw [equals]; exact precise) (by rw [equals]; exact same)
  have e : (fun x data => grid.load
      (Body.staged base a j zs take (fun h y => F h y x) data) z) =
      fun x data => total zs (fun y => F (take y).1 (take y).2.1 x * ((fun y => grid.load (fun v => insertRow base a (take y).1 (take y).2.2 (j,v)) z) y * data y)) := by
    funext x data
    unfold BodyColumns.Grid.load
    split
    · rfl
    · simp only [Lean.Grind.Semiring.zero_mul,Lean.Grind.Semiring.mul_zero,
        Panel.total_zero]
  exact ⟨h.val, by rw [e,← equals]; exact h.property⟩


@[macro_inline] def Reading.stages [DecidableEq S] [DecidableEq X] [DecidableEq (PackedRestriction.Wire R t)] {I h u v : ℕ} {cs : Fin h → ℕ}
    {F : History l → Coord I u v h → X → K hm}
    (g : Reading P B a xs (schedule I u v cs) F) (hb : 4 ≤ base)
    (grid : Grid hm c k t (PackedRestriction.sizes base l) L M R cap a f)
    (point : Slot → PackedRestriction.Wire R t) (at_grid : ∀ u, point u = grid.place u)
    (enough : PackedRestriction.Wide base l t)
    (left right : List Row) (hl : left.Nodup) (hr : right.Nodup)
    (ret : ∀ u ∈ left, ∀ v ∈ right, (u,v) ∈ PackedRestriction.returning t L a)
    (budget : 1+depth l ≤ w.steps)
    (dst : BlockAddr H xs (PackedRestriction.tags base l) R t ↪ S)
    (q : Ports H (schedule (I*(all l).length) (u*left.length) (v*right.length) cs) S) :
    ChainRows.Runs n D C P B s w dst q grid (fun x j =>
      Body.staged base a j (schedule (I*(all l).length) (u*left.length) (v*right.length) cs)
        (PackedBranch.unpack l left right) (fun h y => F h y x)) := by
  apply on_grid dst q grid _ _ budget
  intro j _ z
  exact g.loader hb (schedule_nd ..) grid point at_grid enough (PackedBranch.unpack l left right)
    (take_mem l left right cs) (fun y => ret _ (PackedBranch.choose_mem _ y.2.1) _ (PackedBranch.choose_mem _ y.2.2.1)) (insert_eq l left right hl hr base a) j z

end ThinMatmul.IntegralAlgebra.Recover
