import ChainStageBlocks

/-! One loading wire for all passive indices of the graded reader.
Even when many full histories survive on a given convolution slot,
each selected pair of a history and a terminal address has a unique
preimage. Testing one history at a time suffices for every mask. -/
namespace ThinMatmul.ChainRows.Prefix
open IntegralAlgebra
open IntegralAlgebra.VectorBranch (Fixed Selected On fixed_of_numbers)
open PackedHistory (History Batch)
open MultiTensor (delta)
open IntegralLayers (raw)
open Panel (total total_congr total_zero)
open SingleRun.Spare (reserved)
open ColumnX (padded)
open Lean.Grind (Semiring CommSemiring)
open scoped Classical
noncomputable section
variable {m n D C P B : ℕ} {hm : 0 < m} {l : List Batch}
  {A S X Y Z : Type} {xs : List X} {ys : List Y} {zs : List Z}
  {s : Schedule S} {u : Limit}

def seed : (l : List Batch) → History l
  | [] => ()
  | b::l => (⟨0,PackedHistory.bin_pos b.fit⟩,seed l)

theorem fixed_refl (x : History l) : Fixed 0 x x := by
  induction l with
  | nil => trivial
  | cons b l ih => exact ⟨fun _ => rfl,ih _⟩

structure Mask (hm : 0 < m) (l : List Batch) (ys : List Y) (zs : List Z) where
  hist : Z → History l
  addr : Z → Y
  mark : Z → K hm
  valid : ∀ z ∈ zs, addr z ∈ ys
  bit : ∀ z, mark z = 0 ∨ mark z = 1
  same : ∀ x y, mark x ≠ 0 → mark y ≠ 0 → Fixed 0 (hist x) (hist y) ∧
    (hist x = hist y → addr x = addr y → x = y)

namespace Mask
variable (w : Mask hm l ys zs)

def ranks : History l :=
  if h : ∃ z, w.mark z ≠ 0 then w.hist h.choose else seed l

theorem fixed {z : Z} (h : w.mark z ≠ 0) : Fixed 0 w.ranks (w.hist z) := by
  have e : ∃ z, w.mark z ≠ 0 := ⟨z,h⟩
  rw [ranks,dite_eq_left e]
  exact (w.same _ _ e.choose_spec h).1

def branch (z : Z) : Selected 0 w.ranks :=
  if h : w.mark z ≠ 0 then ⟨w.hist z,w.fixed h⟩ else ⟨w.ranks,fixed_refl _⟩

def find (r : Selected 0 w.ranks) (y : On ys) : Option (On zs) :=
  if h : ∃ i : On zs, w.mark i.1 ≠ 0 ∧ w.branch i.1 = r ∧ w.addr i.1 = y.1
  then some h.choose else none

theorem find_eq (r : Selected 0 w.ranks) (y : On ys) (z : On zs) :
    w.find r y = some z ↔ w.mark z.1 ≠ 0 ∧ w.branch z.1 = r ∧ w.addr z.1 = y.1 := by
  unfold find
  split
  · rename_i h
    obtain ⟨a,b,c⟩ := h.choose_spec
    constructor
    · intro he
      exact (Option.some.inj he) ▸ h.choose_spec
    · rintro ⟨x,u,v⟩
      have eq := congrArg Subtype.val (b.trans u.symm)
      rw [branch,dite_eq_left a,branch,dite_eq_left x] at eq
      exact congrArg some (Subtype.ext ((w.same _ _ a x).2 eq (c.trans v.symm)))
  · rename_i h
    exact ⟨fun e => by contradiction,fun k => (h ⟨z,k⟩).elim⟩

def pulse (z : Z) (c : K hm) (l : Option (On zs)) : K hm :=
  l.elim 0 (fun x => if x.1 = z then c else 0)

theorem pulse_at (z : Z) (hz : z ∈ zs) (c : K hm)
    (r : Selected 0 w.ranks) (y : On ys) :
    pulse z c (w.find r y) =
      one (w.branch z) r (delta (w.addr z) y.1 * (w.mark z * c)) := by
  have iff := w.find_eq r y ⟨z,hz⟩
  by_cases hit : w.find r y = some ⟨z,hz⟩
  · obtain ⟨nz,he,hv⟩ := iff.mp hit
    simp only [hit,pulse,Option.elim_some,ite_true,one,delta,ite_eq_left he,
      ite_eq_left hv,(w.bit z).resolve_left nz,Lean.Grind.Semiring.one_mul]
  have zero : pulse z c (w.find r y) = 0 := by
    cases e : w.find r y with
    | none => rfl
    | some i =>
      have ne : i.1 ≠ z := fun eq => hit (e.trans (congrArg some (Subtype.ext eq)))
      exact ite_eq_right ne
  rw [zero]
  unfold one delta
  split
  · rename_i he
    split
    · rename_i hv
      have h : w.mark z = 0 := Classical.byContradiction fun nz => hit (iff.mpr ⟨nz,he,hv⟩)
      rw [h,Lean.Grind.Semiring.zero_mul,Lean.Grind.Semiring.mul_zero]
    · rw [Lean.Grind.Semiring.zero_mul]
  · rfl

theorem pulse_output (nd : ys.Nodup) (F : History l → Y → X → K hm)
    (x : X) (z : Z) (hz : z ∈ zs) (c : K hm) :
    total ys (fun y => delta (w.addr z) y * (w.mark z * c) * F (w.branch z).val y x) =
      F (w.hist z) (w.addr z) x * (w.mark z * c) := by
  by_cases hit : w.mark z ≠ 0
  · simp only [branch,dite_eq_left hit]
    refine Eq.trans ?_ (MultiTensor.pick ys nd _ (w.valid z hz)
      (fun y => F (w.hist z) y x * (w.mark z * c)))
    exact total_congr _ (fun _ _ => by grind)
  · simp only [not_ne_iff.mp hit,Lean.Grind.Semiring.zero_mul,Lean.Grind.Semiring.mul_zero,total_zero]

end Mask

set_option maxHeartbeats 900000 in
theorem Parallel.load {F : History l → Y → X → K hm}
    (hf : Parallel n D C P B s u xs ys F) (nd : ys.Nodup) (nz : zs.Nodup)
    (room : Cells (padded n D) A xs ↪ S) (dst : Cells (reserved n D) A xs ↪ S)
    (q : Cells (reserved n D) A zs → S)
    (w : A → Mask hm l ys zs) :
    ∃ code : Program hm n D C P B s true (u+wiring),
      ∀ (v : S → K hm) (data : Fin (reserved n D) → A → Z → K hm),
        (∀ i j z, v (q (i,j,z)) = data i j z.val) →
        ∀ i j x, Layer.run (raw code.fs) v (dst (i,j,x)) =
          total zs (fun z => F ((w j).hist z) ((w j).addr z) x.val * ((w j).mark z * data i j z)) := by
  let p := fun j => (w j).ranks
  obtain ⟨src,g,ok⟩ := hf A p room dst
  let req := fun y => (locate src y).bind (fun t =>
    ((w t.2.1.1).find t.2.1.2 t.2.2).map (fun z => (t.1,t.2.1.1,z)))
  let line := fun y => (req y).map q
  let W := Program.wire hm n D C P B s true line
  refine ⟨g.seq W,?_⟩
  intro v data hv i j x
  let U := fun (z : Z) (y : S) => (req y).elim (0 : K hm)
    (fun t => if t.2.2.val = z then data t.1 t.2.1 z else 0)
  have loaded : Layer.run (raw W.fs) v = fun y => total zs (fun z => U z y) := by
    funext y
    change Layer.run (raw (Graded.wire hm n D C P s line).fs) v y = _
    rw [Graded.wire_eval]
    cases e : req y with
    | none => simp only [line,e,Option.map_none,Option.elim_none,U,total_zero]
    | some t =>
      obtain ⟨b,j,z⟩ := t
      simp only [line,e,Option.map_some,Option.elim_some,U,hv]
      refine Eq.trans ((Panel.total_delta zs nz z.val (data b j z.val)).trans
        (ite_eq_left z.property)).symm ?_
      apply total_congr
      intro a _
      split
      · rename_i he
        rw [he]
      · rfl
  rw [show raw (g.seq W).fs = raw W.fs ++ raw g.fs from List.map_append,
    Layer.run_append,loaded,Initial.run_total]
  apply total_congr
  intro z hz
  let addr := (w j).addr z
  let value := (w j).mark z * data i j z
  refine (ok (U z) i j ((w j).branch z) (fun y => delta addr y * value) ?_ x).trans
    ((w j).pulse_output nd F x.val z hz (data i j z))
  intro r y
  refine Eq.trans ?_ ((w j).pulse_at z hz (data i j z) r y)
  simp only [U,req,locate_at,Option.bind_some,Mask.pulse]
  cases (w j).find r y <;> rfl

end
end ThinMatmul.ChainRows.Prefix
