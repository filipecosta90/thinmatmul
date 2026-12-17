import LiveModel
import LiveWindows
import ChainTrimPool

/-! Crop each dot to the product of all possible digits, retaining
the left-hand side of the actual block. Its rows contain all selected
histories even after this stronger crop. -/
namespace ThinMatmul.LiveCap.Site
open PackedBranch IntegralAlgebra ChainRows.Prefix
open IntegralAlgebra.VectorBranch (Selected On)
open ReaderPolicy (Retention)
open BlockVariance (tuples tuples_nd blockMoves Tuple)
open ThinMatmul.Dyadic (level)
open PackedHistory (History)
noncomputable section
open scoped Classical
variable {n d s m : ℕ} {jobs : List Job} {V : Dots} {F G : Shapes s}
    (u : Site n d s jobs V)

def kept : Dots := fun i => PackedPool.entry (V i) u.space

theorem fits : Fits u.kept V := fun _ => Nat.div_mul_le_self _ _

def base : Dots := fun i => (V i/u.space)*(u.space/inputs jobs i)

theorem spaces (i : Fin 3) :
    inputs jobs i ∣ u.space ∧ returned jobs (n^50) V i ≤ u.base i * outputs jobs i := by
  have c := u.capacity i (Retention.one n) (Nat.zero_le _)
  dsimp only at c
  rw [(events_spec jobs i).2.2.1,(events_spec jobs i).2.2.2] at c
  exact ⟨c.1,by simpa only [base,copies,Retention.one,Nat.mul_one,Nat.div_one] using c.2.2⟩

theorem kept_eq : times u.base (inputs jobs) = u.kept := by
  funext i
  exact (Nat.mul_assoc _ _ _).trans (congrArg (V i/u.space * ·) (Nat.div_mul_cancel (u.spaces i).1))

theorem leave : Fits (returned jobs (n^50) V) (times u.base (outputs jobs)) :=
  fun i => (u.spaces i).2

theorem room (hm : 0 < m) (q : Plan s jobs F G) (I : ℕ) :
    Room (jobs.map Job.batch) ((config I u.kept F).tensor (K hm)).xs
      ((config I (returned jobs (n^50) V) G).tensor (K hm)).xs := by
  let cost := fun j : Job => (j.p+1)*(j.b+j.r+j.a)+2*(j.p+1)
  let M := (jobs.map cost).sum
  have fit : ∀ j ∈ jobs, VectorBranch.Oriented.Acceptable M M j := by
    intro j hj
    have h : cost j ≤ M := List.single_le_sum (fun _ _ => Nat.zero_le _) _
      (List.mem_map_of_mem (f:=cost) hj)
    dsimp only [cost] at h
    have := Nat.lt_two_pow_self (n:=M)
    exact ⟨Or.inl (by omega),by omega⟩
  rw [← u.kept_eq]
  intro j
  let inner := (Room.of_reading
    (VectorBranch.Compiled.plan (hm:=hm) q fit I u.base).1 j).some
  let pick := trimX (K hm) I G u.leave
  exact ⟨⟨fun t => inner ⟨t.1,pick t.2⟩,by
    rintro ⟨a,x⟩ ⟨b,y⟩ h
    have eq := inner.injective h
    have ab : a = b := congrArg Sigma.fst eq
    have xy : x = y := pick.injective (congrArg (fun t => t.2) eq)
    rw [ab,xy]⟩⟩

def word := blockMoves s (level n) u.chunk

def passive (I : ℕ) (F : Shapes s) :=
  I * (V 2/u.space * shared s n u.chunk) * u.kept 1 *
    (List.ofFn (MultiState.Shape.x ∘ F)).prod

theorem width (hm : 0 < m) (I : ℕ) (F : Shapes s) :
    (tuples u.word).size * u.passive I F =
      ((config I u.kept F).tensor (K hm)).xs.length := by
  change _ = (MultiState.schedule I (u.kept 2) (u.kept 1) (MultiState.Shape.x ∘ F)).length
  rw [MultiState.schedule,PackedDigit.cross_length,PackedDigit.cross_length,
    PackedDigit.cross_length,BatchRestriction.axes_length]
  simp only [List.length_finRange,passive,kept,PackedPool.entry,word,space,footprint,volume]
  ac_rfl

def rows (hm : 0 < m) (I : ℕ) (F : Shapes s) :
    Tuple u.word × Fin (u.passive I F) ≃ On ((config I u.kept F).tensor (K hm)).xs :=
  let a := tuples u.word
  let e : {x // x ∈ a.entries} ≃ Tuple u.word :=
    ⟨Subtype.val,fun x => ⟨x,a.covers x⟩,fun _ => rfl,fun _ => rfl⟩
  let v := ((tuples_nd u.word).getEquiv _).trans e
  (((v.symm.prodCongr (Equiv.refl _)).trans finProdFinEquiv).trans
    (finCongr (u.width hm I F))).trans ((MultiState.Config.distinct _).1.getEquiv _)

end
end ThinMatmul.LiveCap.Site
