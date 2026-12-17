import Mathlib.Analysis.SpecialFunctions.Log.Basic
import ThinMatmul.StoppedCache

/-! All comparisons in the stopping test and cyclic schedules commute
with the inclusion of rationals in the reals. Equalities are preserved,
including ties at the two inclusive cutoffs. -/
set_option autoImplicit false
namespace ThinMatmul.RationalStop
open WindowPower WeightedScan CyclicScans
variable {S : Type}

noncomputable def real (b : Band S ℚ) : Band S ℝ :=
  ⟨b.lo,b.hi,b.τ,b.positive,fun s => b.grade s,b.charge⟩

noncomputable def lift (r : S → ℚ) (s : S) : ℝ := r s

theorem graded (b : Band S ℚ) (n : ℕ) : (real b).z n = lift (b.z n) := by
  funext s
  simp [Band.z,BlockVariance.scale,real,lift]

theorem scores (r : S → ℚ) (γ : ℚ) (sign : Bool) :
    Cutoff.score (lift r) (γ : ℝ) sign = lift (Cutoff.score r γ sign) := by
  funext s
  cases sign <;> simp [Cutoff.score,Cutoff.signed,lift]

theorem bounded_iff (bs : List (Band S ℚ)) (n : ℕ) (γ R : ℚ) :
    Bounded bs n γ R ↔ Bounded (bs.map real) n (γ : ℝ) (R : ℝ) := by
  simp only [Bounded,List.forall_mem_map,graded,scores,lift,Rat.cast_le]

theorem value_cast (r : S → ℚ) (x : List S) :
    value (lift r) x = ((value r x : ℚ) : ℝ) := by
  induction x <;> simp_all [value,lift]

theorem sum_cast (r : S → ℚ) (x : List S) (n : ℕ) :
    partialSum (stream (lift r) x) n = ((partialSum (stream r x) n : ℚ) : ℝ) := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    rw [partialSum,partialSum,ih,Rat.cast_add]
    simp only [stream,lift]
    split <;> simp

theorem masks (r : S → ℚ) : mask (lift r) = mask r := by
  funext x i
  simp only [mask,CyclicScans.succeeds,sum_cast,Rat.cast_le]

theorem keeps (r : S → ℚ) : keep (lift r) = keep r := by
  funext x
  rw [keep,keep,masks]

theorem req (r : S → ℚ) (xs : List S) (γ : ℚ) (t : ℕ) :
    requested (lift r) xs (γ : ℝ) t = requested r xs γ t := by
  have h (x : List S) : ((t:ℝ)*γ ≤ value (lift r) x) ↔ ((t:ℚ)*γ ≤ value r x) := by
    rw [value_cast]
    exact_mod_cast Iff.rfl
  simp only [requested,h]

theorem stores (r : S → ℚ) (xs : List S) (γ : ℚ) (t : ℕ) :
    Cutoff.stored (lift r) (γ : ℝ) xs t = Cutoff.stored r γ xs t := by
  simp only [Cutoff.stored,scores,req]

theorem marks (b : Band S ℚ) (n : ℕ) (γ : ℚ) (j t : ℕ) (s : Tuple S t) :
    (real b).marked n (γ : ℝ) j t s = b.marked n γ j t s := by
  have h : 3*(t:ℝ)*γ = ((3*(t:ℚ)*γ:ℚ) : ℝ) := by push_cast; rfl
  rw [Band.marked,Band.marked,graded,value_cast,h,←Rat.cast_neg]
  simp only [real,Rat.cast_le]
  congr 5

theorem stops (bs : List (Band S ℚ)) (t : ℕ) (γ : ℚ) (n : ℕ) :
    stop (bs.map real) t (γ : ℝ) n = stop bs t γ n := by
  funext j s
  simp only [stop,List.any_map,Function.comp_def,marks]

theorem lists (bs : List (Band S ℚ)) (all : Schedule S) (t : ℕ) (γ : ℚ) (n : ℕ) :
    cacheList (bs.map real) all t (γ : ℝ) n = cacheList bs all t γ n := by
  simp only [cacheList,List.flatMap_map,Band.saved,graded,stores]
  rfl

theorem slots (bs : List (Band S ℚ)) (all : Schedule S) (t : ℕ) (γ : ℚ) (n : ℕ) :
    cacheSlots (bs.map real) all t (γ : ℝ) n = cacheSlots bs all t γ n := by
  have injective : Function.Injective (fun x : ℕ × Tuple S t => (x.1, entries t x.2)) :=
    fun a b h => Prod.ext (Prod.mk.inj h).1 (entries_inj _ _ _ (Prod.mk.inj h).2)
  apply List.map_injective_iff.mpr injective
  rw [cacheSlots_exact,cacheSlots_exact,lists]

universe u
variable {K : Type u} [Lean.Grind.CommRing K] {J : Type} {P I x y k r t : ℕ}

theorem data_eq (a : Unpadded.Layout J S) (fs : List (Layer.Step K S P))
    (bs : List (Band S ℚ)) (ports : StoppedList.Ports J S K I x y k r t)
    (n : ℕ) (γ : ℚ) :
    StoppedList.data a fs (bs.map real) ports n (γ : ℝ) =
      StoppedList.data a fs bs ports n γ := by
  have e := slots bs a.slots t γ n
  have p : checked fs (bs.map real) t (γ : ℝ) n = checked fs bs t γ n := by
    rw [checked,checked,stops]
  unfold StoppedList.data
  congr

end ThinMatmul.RationalStop
