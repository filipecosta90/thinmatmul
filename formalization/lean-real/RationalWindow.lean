import RationalShear

/-! A window descriptor carries the reference reader and a lookup into
the chart of each physical row. It contains no real scores or offsets.
Run the eight local tests over the rationals and concatenate them in
the original order, with the actual positions of the correction steps. -/
set_option autoImplicit false
namespace ThinMatmul.RationalStop
open WindowPower WindowShear Layer BlockVariance.Reader
universe u
variable {K : Type u} [Lean.Grind.CommRing K] {N h r : ℕ} {S : Type} {g : S → ℝ}

structure Frame (K : Type u) [Lean.Grind.CommRing K] (N h : ℕ) (S : Type) where
  X : Type
  ref : X
  readers : X → List (BlockVariance.Reader K N)
  stage : ∀ x, Stage (readers x)
  get : S → Sigma fun x => Cells (h+1) (roots (readers x))

def frame (h : ℕ) (z : Reset K N r g) : Frame K N h (Carrier (h+1) r S) :=
  ⟨z.X,z.ref,z.readers,z.stage,(Partition.padded (h+1) z.axes_count z.part).get⟩

structure Timing (S : Type) where
  depth : ℕ
  pay : ℕ → Bool
  bs : List (Band S ℚ)

def Timing.join (a b : Timing S) : Timing S :=
  ⟨a.depth+b.depth, fun j => if j < a.depth then a.pay j else b.pay (j-a.depth),
    a.bs ++ b.bs.map (shift a.depth)⟩

def Frame.test (q : Frame K N h S) (hn : 2 ≤ N) (i : Fin 8) : Band S ℚ :=
  { (q.stage q.ref).innerBand (fieldBias : Bias ℚ) h hn i with
    grade := fun s => ((q.stage (q.get s).1).innerBand (fieldBias : Bias ℚ) h hn i).grade
      (q.get s).2 }

def Frame.timing (q : Frame K N h S) (hn : 2 ≤ N) : Timing S :=
  let k := 6*(q.readers q.ref).length + 2
  ⟨k + (q.stage q.ref).actions.length,fun j => decide (k ≤ j),List.ofFn (q.test hn)⟩

def timing (hn : 2 ≤ N) : List (Frame K N h S) → Timing S
  | [] => ⟨0,fun _ => true,[]⟩
  | z::zs => (z.timing hn).join (timing hn zs)

def Timing.close (t : Timing S) (s : S → ℚ) (τ : ℕ) (hτ : 0 < τ) : List (Band S ℚ) :=
  ⟨0,t.depth,τ,hτ,s,t.pay⟩ :: t.bs

def Matches {P : ℕ} (q : Timing S) (x : Tape K P g) :=
  q.depth = x.steps.length ∧ q.pay = x.pay ∧ x.inner = q.bs.map real

omit [Lean.Grind.CommRing K] in
theorem Matches.join {P : ℕ} {a b : Timing S} {x y : Tape K P g}
    (hx : Matches a x) (hy : Matches b y) : Matches (a.join b) (x.join y) := by
  simp only [Matches,Timing.join,Tape.join,List.length_append,List.map_append,List.map_map,
    hx.1,hx.2.1,hx.2.2,hy.1,hy.2.1,hy.2.2]
  exact ⟨trivial,trivial,rfl⟩

omit [Lean.Grind.CommRing K] in
theorem Matches.close {P : ℕ} {a : Timing S} {x : Tape K P g}
    (hx : Matches a x) (s : S → ℚ) (e : g = RationalStop.lift s) (τ : ℕ) (hτ : 0 < τ) :
    x.bands τ hτ = (a.close s τ hτ).map real := by
  simp only [Tape.bands,Timing.close,List.map_cons,real,hx.1,hx.2.1,hx.2.2]
  exact congrArg (fun v => Band.mk 0 x.steps.length τ hτ v x.pay :: a.bs.map real) e

variable (h : ℕ) (hn : 2 ≤ N) (z : Reset K N r g)
local notation "β" => (fieldBias : Bias ℝ)

theorem frame_test (i : Fin 8) (hi : i.val < (z.bundle β h hn).first.inner.length) :
    (z.bundle β h hn).test ⟨i.val,hi⟩ = real ((frame h z).test hn i) := by
  have e (x : z.X) : (z.bundle β h hn).testAt ⟨i.val,hi⟩ x =
      real ((z.stage x).innerBand (fieldBias : Bias ℚ) h hn i) := inner _ _ _ _
  unfold Bundle.test
  simp only [e]
  rfl

theorem frame_matches :
    Matches ((frame h z).timing hn) (z.tape β h hn) := by
  have p := (z.stage z.ref).profile β h hn
  refine ⟨p.1.symm.trans (z.bundle β h hn).length.symm,p.2.1.symm,?_⟩
  change List.ofFn (z.bundle β h hn).test = (List.ofFn ((frame h z).test hn)).map real
  have len : (z.bundle β h hn).first.inner.length = 8 :=
    (z.stage z.ref).inner_length β h hn
  apply List.ext_getElem
  · rw [List.length_map,List.length_ofFn,List.length_ofFn,len]
  · intro j hj hk
    rw [List.getElem_ofFn,List.getElem_map,List.getElem_ofFn]
    exact frame_test h hn z ⟨j,by simpa using hk⟩ _

theorem sequence (zs : List (Reset K N r g)) :
    Matches (timing hn (zs.map (frame h))) (Reset.sequence β h hn zs) := by
  induction zs with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons a zs ih => exact (frame_matches h hn a).join ih

theorem sequence_bands (zs : List (Reset K N r g)) (s : S → ℚ)
    (e : g = RationalStop.lift s) (τ : ℕ) (hτ : 0 < τ) :
    (Reset.sequence β h hn zs).bands τ hτ =
      ((timing hn (zs.map (frame h))).close (s ∘ Prod.snd) τ hτ).map real :=
  (sequence h hn zs).close _ (by rw [e];rfl) _ _

/-- The chart's outer grade uses the complete tuple of split digits. -/
theorem sequence_center {ms : List BlockVariance.Move}
    (digits : S → BlockVariance.Tuple ms)
    (zs : List (Reset K N r (BlockVariance.center ℝ ms ∘ digits)))
    (τ : ℕ) (hτ : 0 < τ) :
    (Reset.sequence β h hn zs).bands τ hτ =
      ((timing hn (zs.map (frame h))).close
        ((BlockVariance.center ℚ ms ∘ digits) ∘ Prod.snd) τ hτ).map real :=
  sequence_bands h hn zs _ (funext fun i => center ms (digits i)) τ hτ

end ThinMatmul.RationalStop
