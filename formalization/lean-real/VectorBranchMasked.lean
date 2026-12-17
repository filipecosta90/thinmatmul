import VectorBranchPlan

/-!
# A masked branch sum on one slot

Load each live terminal coordinate into the entry for its history
and terminal address. Disjointness within the slot ensures that no
two values request the same register. This step only copies or
zeros entries, even when no live branch remains.
-/
namespace ThinMatmul.IntegralAlgebra.VectorBranch
open MultiTensor (delta)
open PackedHistory (Batch History numbers empty)
open IntegralLayers (raw cleared exponent)
open Panel (total)
open BodyColumns.Action (pad pad_image)
noncomputable section
open Classical
variable {m P B d base : ℕ} {hm : 0 < m} {a : Fin 3} {l : List Batch}
    {X Y Z : Type} {xs : List X} {ys : List Y} {zs : List Z}

structure Loader (hm : 0 < m) (P B d : ℕ) (xs : List X) (zs : List Z)
    (act : X → (Z → K hm) → K hm) where
  line : On xs → Option (On zs)
  fs : StepList hm (On xs) P
  len : fs.length ≤ d
  scale : exponent fs = 0
  bits : ∀ f ∈ cleared fs, EdgeBits m B f
  load : ∀ (data : Z → K hm) x,
    Layer.run (raw fs) (fun y => (line y).elim 0 (fun z => data z.val)) x = act x.val data

abbrev Live (zs : List Z) (mark : Z → K hm) := {z : On zs // mark z.val ≠ 0}

namespace Loader
variable {F : Z → X → K hm} {mark : Z → K hm}

theorem make (nd : zs.Nodup) (bit : ∀ z, mark z = 0 ∨ mark z = 1)
    (c : Small hm P B d (fun (z : Live zs mark) (x : On xs) => F z.val.val x.val)) :
    Nonempty (Loader hm P B d xs zs (fun x data =>
      total zs (fun z => F z x * (mark z * data z)))) := by
  obtain ⟨c,hc⟩ := c
  let line := fun y => if h : ∃ z, c.entry z = y then some h.choose.val else none
  refine ⟨line,c.fs,hc,c.scale,c.bits,?_⟩
  intro data x
  let point := fun (z : On zs) (y : On xs) =>
    if h : mark z.val ≠ 0 then data z.val * delta (c.entry ⟨z,h⟩) y else 0
  have loaded : (fun y => (line y).elim 0 (fun z => data z.val)) =
      fun y => total zs.attach (fun z => point z y) := by
    funext y
    unfold line
    split
    · rename_i h
      refine Eq.trans (MultiTensor.pick _ nd.attach h.choose.val (List.mem_attach _ _)
        (fun z => data z.val)).symm ?_
      refine Panel.total_congr _ ?_
      intro z _
      have he := h.choose_spec
      unfold point
      split
      · rename_i hz
        have iff : c.entry ⟨z,hz⟩ = y ↔ h.choose.val = z := by
          exact ⟨fun e => congrArg Subtype.val (c.inj (he.trans e.symm)),
            fun e => (congrArg c.entry (Subtype.ext e.symm)).trans he⟩
        simp only [delta,iff]
        exact Lean.Grind.CommSemiring.mul_comm ..
      · rename_i hz
        have ne : h.choose.val ≠ z := fun e => hz (e ▸ h.choose.property)
        simp [delta,ne,Lean.Grind.Semiring.zero_mul]
    · rename_i h
      refine Eq.trans (Panel.total_zero zs.attach).symm ?_
      refine Panel.total_congr _ ?_
      intro z _
      unfold point
      split
      · rename_i hz
        have ne : c.entry ⟨z,hz⟩ ≠ y := fun e => h ⟨_,e⟩
        simp [delta,ne,Lean.Grind.Semiring.mul_zero]
      · rfl
  rw [loaded,Initial.run_total _ _ point,← attached zs]
  apply Panel.total_congr
  intro z _
  by_cases h : mark z.val ≠ 0
  · have one := (bit z.val).resolve_left h
    have eq : point z = fun y => data z.val * delta (c.entry ⟨z,h⟩) y :=
      funext fun _ => dite_eq_left h
    rw [eq,scale_run,c.run,one,Lean.Grind.Semiring.one_mul]
    exact Lean.Grind.CommSemiring.mul_comm ..
  · have eq : point z = fun _ => 0 := funext fun _ => dite_eq_right h
    rw [eq,not_ne_iff.mp h,Lean.Grind.Semiring.zero_mul,Lean.Grind.Semiring.mul_zero]
    simpa only [Lean.Grind.Semiring.zero_mul] using (scale_run (raw c.fs) (fun _ => 0) 0 x)
end Loader

theorem Reading.masked {F : History l → Y → X → K hm}
    (c : Reading P B a xs ys F) (hb : 4 ≤ base) (nd : zs.Nodup)
    (hist : Z → History l) (addr : Z → Y)
    (mem : ∀ z ∈ zs, addr z ∈ ys)
    (mark : Z → K hm) (bit : ∀ z, mark z = 0 ∨ mark z = 1)
    (eq : ∀ i j, mark i ≠ 0 → mark j ≠ 0 →
      numbers base empty (hist i) a = numbers base empty (hist j) a ∧
        (hist i = hist j → addr i = addr j → i = j)) :
    Nonempty (Loader hm P B (depth l) xs zs (fun x data =>
      total zs (fun z => F (hist z) (addr z) x * (mark z * data z)))) := by
  apply Loader.make (F:=fun z => F (hist z) (addr z)) nd bit
  by_cases live : Nonempty (Live zs mark)
  · obtain ⟨z⟩ := live
    let u := hist z.val.val
    let j : Live zs mark → Σ _ : Selected a u, On ys :=
      fun y => ⟨⟨hist y.val.val,fixed_of_numbers hb _ _ (eq _ _ z.property y.property).1⟩,
        addr y.val.val,mem _ y.val.property⟩
    have inj : Function.Injective j := by
      intro x y e
      exact Subtype.ext (Subtype.ext ((eq _ _ x.property y.property).2
        (congrArg (fun t => t.1.val) e) (congrArg (fun t => t.2.val) e)))
    exact (c u).input j inj (fun _ _ => rfl)
  · let j : Live zs mark → On xs := fun y => (live ⟨y⟩).elim
    exact ⟨(Circuit.route hm P B j (fun y => (live ⟨y⟩).elim)).eq
      (fun y => (live ⟨y⟩).elim),Nat.zero_le _⟩

end
end ThinMatmul.IntegralAlgebra.VectorBranch
