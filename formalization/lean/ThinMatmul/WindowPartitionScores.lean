import ThinMatmul.WindowBundleTape
import ThinMatmul.WindowCache
import ThinMatmul.WindowScore

/-!
# Inner tests on a partition of a common array

Rows of different residue classes may have different grades and local
distributions. Their moment estimates add with the actual row counts.
The common cap is pointwise, so it needs no counting assumption.
-/
namespace ThinMatmul.WindowPower.Bundle
open Lean.Grind Std WeightedScan GradedMoments
attribute [local instance] Semiring.natCast
universe u v
variable {K : Type u} {A : Type v} [Field A] [LE A] [LT A] [LawfulOrderLT A]
    [IsLinearOrder A] [OrderedRing A] {X S : Type} {I : X → Type} {P n : Nat}
    {γ R : A} {g : S → A} {p : Partition S I} (b : Bundle K P g p)

omit [LE A] [LT A] [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A] in
theorem normalized (r : b.Test) (n : Nat) (x : X) (i : I x) :
    (b.test r).z n (p.put x i) = (b.testAt r x).z n i := by
  have step : (b.testAt r x).τ = (b.test r).τ := congrArg Tick.τ (b.tick r x)
  rw [Band.z,Band.z,step,b.heights]

omit [LT A] [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A] in
theorem bounded (input : ∀ x, Bounded (b.localRun x).inner n γ R) :
    Bounded b.tape.inner n γ R := by
  intro a ha sign
  obtain ⟨r,rfl⟩ := List.mem_ofFn.mp ha
  refine p.all_slots ?_
  intro x i
  rw [Cutoff.score,Cutoff.signed,b.normalized]
  exact input x (b.testAt r x) (b.listed r x) sign i

variable (s : Schedule S) (sx : ∀ x, Schedule (I x)) (xs : List X)
    (perm : s.entries.Perm (xs.flatMap fun x => (sx x).entries.map (p.put x)))
    {E : Exponential A}

include perm in
omit [LT A] [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A] in
theorem distributed (input : ∀ x, ∀ a ∈ (b.localRun x).inner,
    Distributed (a.z n) γ (sx x).entries) :
    ∀ a ∈ b.tape.inner, Distributed (a.z n) γ s.entries := by
  intro a ha
  obtain ⟨r,rfl⟩ := List.mem_ofFn.mp ha
  refine Distributed.perm ?_ perm.symm
  clear perm
  induction xs with
  | nil => exact .zero [] (by simp)
  | cons x xs ih =>
    exact .append (BlockVariance.reindex (input x _ (b.listed r x)) (p.put x)
      _ (b.normalized r n x)) ih

include perm in
omit [LawfulOrderLT A] in
theorem moments (input : ∀ x, Moments (b.localRun x).inner (sx x) γ n E) :
    Moments b.tape.inner s γ n E := by
  intro a ha sign
  obtain ⟨r,rfl⟩ := List.mem_ofFn.mp ha
  let f := E.e ∘ Cutoff.signed ((b.test r).z n) sign
  change (s.entries.map f).sum ≤ (s.entries.length:A)*E.e γ
  rw [perm_sum _ _ (perm.map f),perm.length_eq]
  clear perm
  induction xs with
  | nil => simp [Semiring.natCast_zero,Semiring.zero_mul,Std.le_refl]
  | cons x xs ih =>
    have row : f ∘ p.put x = E.e ∘ Cutoff.signed ((b.testAt r x).z n) sign := by
      funext i
      simp only [f,Function.comp_apply,Cutoff.signed,b.normalized]
    rw [List.flatMap_cons,List.map_append,append_sum,List.map_map,row,
      List.length_append,List.length_map,Semiring.natCast_add,Semiring.right_distrib]
    exact OrderedAdd.add_le_add (input x _ (b.listed r x) sign) ih

end ThinMatmul.WindowPower.Bundle

namespace ThinMatmul.BlockVariance.Reader.Stage
open Lean.Grind Std GradedMoments WindowPower WeightedScan WindowScore
open Layer (Bias)
attribute [local instance] Semiring.natCast
universe u v
variable {K : Type u} [CommRing K] {A : Type v} [Field A] [LE A] [LT A]
    [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A]
    {N d m : Nat} {l : List (Reader K N)} (bias : Bias A) (h : Nat)
    (hn : 2 ≤ N) (w : Stage l)

theorem inner_laws (few : l.length ≤ 2*d) :
    ∀ a ∈ (Tape.ofChunk (w.compile bias h hn)).inner,
      Distributed (a.z N) (gap A N d) (WindowShear.slots (h+1) (roots l)).entries := by
  let ok := fun i (q : WindowShear.Cells (h+1) (roots l) → A) =>
    Distributed (fun s => scale A N i * q s) (gap A N d)
      (WindowShear.slots (h+1) (roots l)).entries
  change (Tape.ofChunk (w.compile bias h hn)).Scores ok
  apply Tape.join_scores
  · apply Tape.shears_scores
    intro b hb
    exact WindowShear.varied_law bias h (roots l) (by omega : 0 < N)
      (by simpa [roots] using few) w.choice (Window.Split.fit hn) b hb
  · exact fun _ e => False.elim (List.not_mem_nil e)

theorem inner_moments (hd : 0 < d) (few : l.length ≤ 2*d)
    (E : Exponential A) (localExp : LocalBounds E) :
    Moments (Tape.ofChunk (w.compile bias h hn)).inner (WindowShear.slots (h+1) (roots l))
      (gap A N d) N E :=
  fun b hb => signed_moment E localExp (Std.le_of_lt (Window.Split.gap_pos (by omega) hd))
    (w.inner_laws bias h hn few b hb)

theorem inner_grades :
    ∀ a ∈ (Tape.ofChunk (w.compile bias h hn)).inner, ∀ z, Within l.length (a.grade z) := by
  change (Tape.ofChunk (w.compile bias h hn)).Scores (fun _ q => ∀ z, Within l.length (q z))
  apply Tape.join_scores
  · apply Tape.shears_scores
    intro b hb z
    exact (varied bias h (roots l) w.choice (Window.Split.fit hn) b hb z).raise
      (by rw [roots,List.length_map]; omega)
  · exact fun _ e => False.elim (List.not_mem_nil e)

theorem inner_cap (hd : 0 < d) (many : l.length ≤ m) :
    Bounded (Tape.ofChunk (w.compile bias h hn)).inner N (gap A N d)
      (((N*m+1:Nat):A)*gap A N d) :=
  fun a ha sign z => scaled (by omega) a.positive hd a.grade z
    ((w.inner_grades bias h hn a ha z).raise many) sign

end ThinMatmul.BlockVariance.Reader.Stage

namespace ThinMatmul.WindowPower.Partition
variable {S X : Type} {I : X → Type} (p : Partition S I)
    (sx : ∀ x, Schedule (I x)) (xs : Schedule X)

def enumerated : Schedule S where
  entries := xs.entries.flatMap fun x => (sx x).entries.map (p.put x)
  covers s := List.mem_flatMap.mpr ⟨(p.get s).1,xs.covers _,
    List.mem_map.mpr ⟨(p.get s).2,(sx _).covers _,p.right s⟩⟩

theorem enumerated_distinct (nd : ∀ x, (sx x).entries.Nodup) (nx : xs.entries.Nodup) :
    (p.enumerated sx xs).entries.Nodup := by
  refine List.pairwise_flatMap.mpr ⟨?_,?_⟩
  · intro x _
    apply List.Pairwise.map _ _ (nd x)
    intro a c ne eq
    have e := congrArg p.get eq
    rw [p.left,p.left] at e
    cases e
    exact ne rfl
  · apply List.Pairwise.imp _ nx
    intro x y ne a ha c hc eq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hc
    have e := congrArg p.get eq
    rw [p.left,p.left] at e
    exact ne (congrArg Sigma.fst e)

/-- Any common ordering without repetitions gives the permutation
required in the moment transfer. -/
theorem rows_perm (s : Schedule S) (ns : s.entries.Nodup)
    (nd : ∀ x, (sx x).entries.Nodup) (nx : xs.entries.Nodup) :
    s.entries.Perm (xs.entries.flatMap fun x => (sx x).entries.map (p.put x)) := by
  apply (List.perm_ext_iff_of_nodup ns (p.enumerated_distinct sx xs nd nx)).mpr
  exact fun a => ⟨fun _ => (p.enumerated sx xs).covers a,fun _ => s.covers a⟩

end ThinMatmul.WindowPower.Partition
