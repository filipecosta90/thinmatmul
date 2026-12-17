import ThinMatmul.WindowPadding

/-!
# Correctness of the short list for the original block

The desired operators appear in parent-to-child order within each
window. The windows themselves are scheduled in execution order.
Padding is applied once to the input. The tensor power acts on an
arbitrary array, with no separability assumption on that array.
-/
namespace ThinMatmul.BlockVariance.Reader.Stage
open Lean.Grind Std ThinMatmul.Layer ThinMatmul.WindowShear ThinMatmul.SpareCopies
open ThinMatmul.WindowPower (Tape cacheSlots checked cache power liftMap)
open ThinMatmul.GradedExpansion (Plan)
open ThinMatmul.ScanCost (cutoff)
universe u v
variable {K : Type u} [CommRing K] {A : Type v} [Field A] [LE A] [LT A]
    [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A]
    {N d k : Nat} {l : List (Reader K N)}
    (bias : Bias A) (h : Nat) (hn : 2 ≤ N) (ws : List (Stage l))

abbrev axis (l : List (Reader K N)) := factors (roots l)
abbrev padAll (h : Nat) (l : List (Reader K N)) := axes (padding h) (axis l)

def original : List (Stage l) → Op K (Coords (roots l))
  | [] => id
  | a::as => original as ∘ Window.compose (a.actions.map Window.Action.full)

theorem one (w : Stage l) (v : Vec K (Cells h (roots l))) :
    Layer.run (w.compile bias h hn).steps (padAll h l v) =
      padAll h l (perCopy h (axis l) (original [w]) v) := by
  have eq := w.copies bias h hn v
  dsimp only at eq
  rw [Wire.pads_eq] at eq
  apply by_copies
  intro j
  rcases live_or_spare h _ j with ⟨i,rfl⟩ | spare
  · rw [padAll,padding_copy,perCopy_read]
    exact eq.1 i
  · rw [padAll,spare_zero _ _ spare]
    exact eq.2 j spare

theorem run (v : Vec K (Cells h (roots l))) :
    Layer.run (steps bias h hn ws) (padAll h l v) =
      padAll h l (perCopy h (axis l) (original ws) v) := by
  induction ws generalizing v with
  | nil =>
    have e : perCopy h (axis l) (original []) v = v := by
      apply by_copies
      intro j
      rw [perCopy_read]; rfl
    rw [e]; rfl
  | cons w ws ih =>
    change Layer.run ((w.compile bias h hn).steps ++ steps bias h hn ws) _ = _
    rw [Layer.run_append,one,ih]
    apply congrArg (padAll h l)
    apply by_copies
    intro j
    rw [perCopy_read,perCopy_read,perCopy_read]
    rfl

theorem tensor_run (t : Nat) :
    power (Layer.run (steps bias h hn ws)) t ∘ liftMap (padAll h l) t =
      liftMap (padAll h l) t ∘ power (perCopy h (axis l) (original ws)) t := by
  have linear : Linear (Layer.run (steps bias h hn ws)) := by
    rw [← WindowPower.series_eq]
    exact WindowPower.series_linear _ _
  exact WindowPower.intertwine (slots h (roots l)) linear
    (axes_linear _ (fun _ => pad_linear) _) (pad_injective _ _) (run bias h hn ws) t

variable [DecidableLE A]

theorem short_list (hk : 0 < k) (hd : 0 < d) (t : Nat)
    (s : WindowPower.Tuple (Cells (h+1) (roots l)) t) :
    let fs := steps bias h hn ws
    let bs := intervals bias h hn ws hk
    let γ := gap A N d
    let terms := (checked fs bs t γ N).expand fs.length s
    terms.length ≤ 2^t * (2*(fs.length*(N^5*N^192))+1)^
      (t+cutoff (6*t*d*(2*k+16*ws.length)) N) ∧
    (∀ z ∈ terms, z.depth = 0 ∨
      (z.depth,z.slot) ∈ cacheSlots bs (slots (h+1) (roots l)) t γ N) ∧
    ∀ (x : WindowPower.Tuple (Cells h (roots l)) t → K) (y : K),
      let inject := liftMap (padAll h l) t
      Plan.sumOn terms (fun z => cache fs t (inject x) z.depth z.slot * (z.coeff * y)) =
        inject (power (perCopy h (axis l) (original ws)) t x) s * y := by
  obtain ⟨count,stored,eq⟩ := expansion bias h hn ws hk hd t s
  refine ⟨count,stored,fun x y => ?_⟩
  exact (eq _ y).trans (congrArg (fun v => v s * y) (congrFun (tensor_run bias h hn ws t) x))

end ThinMatmul.BlockVariance.Reader.Stage
