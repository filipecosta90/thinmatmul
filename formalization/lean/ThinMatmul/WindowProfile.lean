import ThinMatmul.WindowTick
import ThinMatmul.WindowMultiProof

/-!
# Common time coordinates for one reader window

The swap, three shears, swap, and three shears have fixed durations.
Only the following corrections charge the outer grade. The clock is
independent of the residue chart and of the matrix in each row.
-/
namespace ThinMatmul.WindowPower
open Lean.Grind Layer WindowShear
universe u v
variable {K : Type u} {A : Type v} [CommRing A] {S : Type} {g : S → A} {P : Nat}

def Tick.shift (k : Nat) (x : Tick) : Tick :=
  ⟨k+x.lo,k+x.hi,x.τ,fun j => x.charge (j-k)⟩

omit [CommRing A] in
theorem Band.tick_shift (k : Nat) (b : Band S A) :
    (shift k b).tick = b.tick.shift k := rfl

def Tick.spans : List Nat → List Tick
  | [] => []
  | k::ks => ⟨0,k,2,fun _ => true⟩ :: (spans ks).map (Tick.shift k)

theorem Tick.spans_length (ks : List Nat) : (spans ks).length = ks.length := by
  induction ks with
  | nil => rfl
  | cons k ks ih => rw [spans,List.length_cons,List.length_map,ih,List.length_cons]

namespace Tape
theorem ticks_join (x y : Tape K P g) :
    (x.join y).inner.map Band.tick =
      x.inner.map Band.tick ++ (y.inner.map Band.tick).map (Tick.shift x.steps.length) := by
  simp only [join,List.map_append,List.map_map]
  rfl

variable [LE A] (l : Program K S A P) (fix : ∀ f ∈ Program.steps l, Fixed g f)

theorem ticks_shears :
    (shears l fix).inner.map Band.tick = Tick.spans (l.map fun b => b.steps.length) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [shears,ticks_join,ih,List.map_cons,Tick.spans]
    rfl

theorem pay_shears (j : Nat) :
    (shears l fix).pay j = decide ((Program.steps l).length ≤ j) := by
  induction l generalizing j with
  | nil => simp [shears,empty,corrections,Program.steps]
  | cons b l ih =>
    rw [shears]
    simp only [join,shear,Program.steps,List.flatMap_cons,List.length_append]
    by_cases e : j < b.steps.length
    · erw [ite_eq_left e]
      exact (_root_.decide_eq_false (by omega)).symm
    · erw [ite_eq_right e,ih]
      simp only [Program.steps]
      erw [decide_eq_decide]
      omega

variable (c : Chunk K S A P g)

theorem ticks_chunk :
    (ofChunk c).inner.map Band.tick = Tick.spans (c.inside.map fun b => b.steps.length) := by
  rw [ofChunk,ticks_join,ticks_shears,corrections]
  simp

theorem pay_chunk :
    (ofChunk c).pay = fun j => decide ((Program.steps c.inside).length ≤ j) := by
  funext j
  simp only [ofChunk,join,shears_steps,pay_shears,corrections]
  split
  · rfl
  · exact (decide_eq_true (by omega)).symm

end Tape
end ThinMatmul.WindowPower

namespace ThinMatmul.BlockVariance.Reader.Stage
open Lean.Grind Std Layer WindowPower WindowShear
universe u v u' v'
variable {K : Type u} [CommRing K] {A : Type v} [Field A] [LE A] [LT A]
    [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A]
    {N : Nat} {l : List (Reader K N)} (bias : Bias A) (h : Nat) (hn : 2 ≤ N) (w : Stage l)

def durations (r : Nat) := [1,r,r,r,1,r,r,r]

theorem durations_compile :
    (w.compile bias h hn).inside.map (fun b => b.steps.length) = durations l.length := by
  simp only [compile,chunk,widenProgram,Function.comp_def,widenBlock_length,
    varyBlocks,varyRound,List.map_append,List.map_cons,List.map_nil,vary_steps]
  rw [show (roots l).length = l.length from List.length_map _]
  rfl

theorem profile :
    let x := Tape.ofChunk (w.compile bias h hn)
    x.steps.length = 6*l.length + 2 + w.actions.length ∧
    x.pay = (fun j => decide (6*l.length + 2 ≤ j)) ∧
    x.inner.map Band.tick = Tick.spans (durations l.length) := by
  dsimp only
  refine ⟨by rw [Tape.chunk_steps,w.depth],?_,?_⟩
  · rw [Tape.pay_chunk]
    erw [compile,chunk,widenProgram_depth,WindowShear.vary_depth]
    rw [show (roots l).length = l.length from List.length_map _]
  · rw [Tape.ticks_chunk,durations_compile]

theorem inner_length : (Tape.ofChunk (w.compile bias h hn)).inner.length = 8 := by
  have eq := congrArg List.length (w.profile bias h hn).2.2
  rw [List.length_map,Tick.spans_length] at eq
  exact eq

def innerBand (i : Fin 8) :=
  (Tape.ofChunk (w.compile bias h hn)).inner[i.val]'(by rw [w.inner_length]; exact i.isLt)

variable {K' : Type u'} [CommRing K'] {A' : Type v'} [Field A'] [LE A'] [LT A']
    [LawfulOrderLT A'] [IsLinearOrder A'] [OrderedRing A']
    {N' : Nat} {l' : List (Reader K' N')} (bias' : Bias A') (h' : Nat) (hn' : 2 ≤ N')
    (w' : Stage l') (readers : l.length = l'.length) (actions : w.actions.length = w'.actions.length)

include readers actions in
theorem synchronous :
    let x := Tape.ofChunk (w.compile bias h hn)
    let y := Tape.ofChunk (w'.compile bias' h' hn')
    x.steps.length = y.steps.length ∧ x.pay = y.pay ∧
      x.inner.map Band.tick = y.inner.map Band.tick := by
  obtain ⟨d,p,b⟩ := w.profile bias h hn
  obtain ⟨d',p',b'⟩ := w'.profile bias' h' hn'
  rw [readers,actions] at d
  rw [readers] at p b
  exact ⟨d.trans d'.symm,p.trans p'.symm,b.trans b'.symm⟩

include readers in
theorem inner_tick (i : Fin 8) :
    (w.innerBand bias h hn i).tick = (w'.innerBand bias' h' hn' i).tick := by
  have e := (w.profile bias h hn).2.2
  rw [readers,← (w'.profile bias' h' hn').2.2] at e
  have eq := congrArg (fun l => l[i.val]?) e
  simp only [List.getElem?_map,List.getElem?_eq_getElem
    (by rw [w.inner_length]; exact i.isLt : i.val < (Tape.ofChunk (w.compile bias h hn)).inner.length),
    List.getElem?_eq_getElem (by rw [w'.inner_length]; exact i.isLt :
      i.val < (Tape.ofChunk (w'.compile bias' h' hn')).inner.length),Option.map_some,Option.some.injEq] at eq
  exact eq

end ThinMatmul.BlockVariance.Reader.Stage

namespace ThinMatmul.WindowPower.Tape
open Lean.Grind
universe u v u' v'
variable {K : Type u} {A : Type v} [CommRing A] {S : Type} {g : S → A} {P : Nat}
    {K' : Type u'} {A' : Type v'} [CommRing A'] {S' : Type} {g' : S' → A'} {P' : Nat}

/-- Concatenation transports the common clock, including the shifts
of inner intervals from the second tape. -/
theorem synchronous_join {x y : Tape K P g} {x' y' : Tape K' P' g'}
    (head : x.steps.length = x'.steps.length ∧ x.pay = x'.pay ∧
      x.inner.map Band.tick = x'.inner.map Band.tick)
    (tail : y.steps.length = y'.steps.length ∧ y.pay = y'.pay ∧
      y.inner.map Band.tick = y'.inner.map Band.tick) :
    (x.join y).steps.length = (x'.join y').steps.length ∧ (x.join y).pay = (x'.join y').pay ∧
      (x.join y).inner.map Band.tick = (x'.join y').inner.map Band.tick := by
  refine ⟨?_,?_,?_⟩
  · simp only [join,List.length_append,head.1,tail.1]
  · funext j
    simp only [join,head.1,head.2.1,tail.2.1]
  · rw [ticks_join,ticks_join,head.1,head.2.2,tail.2.2]

end ThinMatmul.WindowPower.Tape

namespace ThinMatmul.BlockVariance.Reader.Stage
open Lean.Grind Std Layer WindowPower
universe u v u' v'
variable {K : Type u} [CommRing K] {A : Type v} [Field A] [LE A] [LT A]
    [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A]
    {N : Nat} {l : List (Reader K N)} (bias : Bias A) (h : Nat) (hn : 2 ≤ N)
    (ws : List (Stage l))
    {K' : Type u'} [CommRing K'] {A' : Type v'} [Field A'] [LE A'] [LT A']
    [LawfulOrderLT A'] [IsLinearOrder A'] [OrderedRing A']
    {N' : Nat} {l' : List (Reader K' N')} (bias' : Bias A') (h' : Nat) (hn' : 2 ≤ N')
    (ws' : List (Stage l')) (readers : l.length = l'.length)
    (actions : ws.map (fun w => w.actions.length) = ws'.map (fun w => w.actions.length))
include readers actions

theorem synchronous_list :
    let x := Tape.block (program bias h hn ws)
    let y := Tape.block (program bias' h' hn' ws')
    x.steps.length = y.steps.length ∧ x.pay = y.pay ∧
      x.inner.map Band.tick = y.inner.map Band.tick := by
  induction ws generalizing ws' with
  | nil =>
    cases ws' with
    | nil => exact ⟨rfl,rfl,rfl⟩
    | cons => cases actions
  | cons w ws ih =>
    cases ws' with
    | nil => cases actions
    | cons w' ws' =>
      obtain ⟨a,b⟩ := List.cons.inj actions
      exact Tape.synchronous_join (synchronous bias h hn w bias' h' hn' w' readers a)
        (ih ws' b)

theorem synchronous_intervals {k : Nat} (hk : 0 < k) :
    (steps bias h hn ws).length = (steps bias' h' hn' ws').length ∧
    (intervals bias h hn ws hk).map Band.tick = (intervals bias' h' hn' ws' hk).map Band.tick := by
  obtain ⟨d,p,b⟩ := synchronous_list bias h hn ws bias' h' hn' ws' readers actions
  constructor
  · rwa [steps,steps,← Tape.block_steps,← Tape.block_steps]
  · rw [intervals,intervals,Tape.intervals,Tape.intervals,Tape.bands,Tape.bands,
      List.map_cons,List.map_cons,b]
    exact congrArg (· :: _) (show (⟨0,_,_,_⟩ : Tick) = ⟨0,_,_,_⟩ from by rw [d,p])

end ThinMatmul.BlockVariance.Reader.Stage
