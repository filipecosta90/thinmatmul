import ChainResetParallel

/-! Validity of physical singleton cells. Only the active class bits
and the held integer are tested. A previous window may change any
other coordinates, including the chart index of a later window. -/
namespace ThinMatmul.ChainRows.Prefix.Machine.Live
open IntegralAlgebra VectorBranch
open ReaderPolicy PackedHistory
open BlockVariance (Reader)
open BlockVariance.Reader (Cursor Word roots)
open WindowShear (coordLabels)
noncomputable section
variable {m n r B : ℕ} {X Y : Type} {xs : List X} {ys : List Y}
    {g : On xs → ℝ} {l : List Batch} {p : History l}
    {a : List (Reader (E m) n)}

def lookup (s : Setup a) (q : Word a) :=
  recover s.leg s.held (s.layout.bits q) s.policy 0

def read (W : WindowData (E m) n r g) (i : On xs) : Option (List (List ℕ)) :=
  let z := W.part.get i
  lookup (W.setup z.1) (coordLabels (roots (W.readers z.1)) z.2)

theorem at_put (W : WindowData (E m) n r g) (x : W.X) (z : BlockVariance.Reader.Space (W.readers x)) :
    read W (W.part.put x z) = lookup (W.setup x) (coordLabels (roots (W.readers x)) z) := by
  exact congrArg (fun p : Σ i, BlockVariance.Reader.Space (W.readers i) =>
    lookup (W.setup p.1) (coordLabels (roots (W.readers p.1)) p.2)) (W.part.left x z)

theorem live_iff (W : WindowData (E m) n r g) (i : On xs) :
    W.valid i ↔ ∃ u, read W i = some u := by
  constructor
  · intro h
    obtain ⟨w,ok⟩ := h _ _ (W.part.right i)
    exact ⟨_,recover_exact _ _ _ _ w 0 ok⟩
  · rintro ⟨u,hu⟩ x z rfl
    rw [at_put,lookup] at hu
    obtain ⟨w,hw,_⟩ := (recover_iff ..).mp hu
    exact ⟨w,hw⟩

/-- A chart of the current window changes no decisions in the later
window. This test is one-way and only applies to successful reads. -/
def Outside (W U : WindowData (E m) n r g) : Prop :=
  ∀ x z z' u, read U (W.part.put x z) = some u →
    read U (W.part.put x z') = some u

theorem independent {ws : WindowData.Windows (E m) n r g}
    (order : ws.Pairwise Outside) : WindowData.independent ws := by
  induction ws with
  | nil => trivial
  | cons W ws ih =>
    obtain ⟨prior,later⟩ := List.pairwise_cons.mp order
    refine ⟨?_,ih later⟩
    intro x z z' live U hu
    obtain ⟨u,h⟩ := (live_iff U _).mp (live U hu)
    exact (live_iff U _).mpr ⟨u,prior U hu x z z' u h⟩

/-- Nothing is required of inactive digits or of the fine index
within a class, even for several digits on the same root. -/
def Digits (s : Setup a) (q : Word a) (w : History s.batches) :=
  ∀ t f, ideal s.policy w [] t = some f → ∀ root, f.reads s.leg root →
    ∃ (b : Reader (E m) n) (i : Cursor b a) (k : Fin b.m),
      i.index = root ∧ s.layout.time i k = t ∧
      ((i.label q k).fst = true ↔ root ∈ (execute s.policy w)[t]?.getD [])

theorem digits (s : Setup a) (q : Word a) (w : History s.batches)
    (good : Digits s q w) :
    Branches s.leg (s.layout.bits q) s.policy w 0 := by
  apply (branches_iff _ _ _ _ [] 0).mpr
  intro t f hf root hr
  obtain ⟨b,i,k,rfl,rfl,h⟩ := good t f hf root hr
  rw [Nat.zero_add,s.layout.bit]
  exact h

def Placed (B : ℕ) (W : WindowData (E m) n r g) (y : On xs) :=
  let z := W.part.get y
  let s := W.setup z.1
  ∃ w : History s.batches, ∃ columns : PackedHistory.Columns,
    s.held = ReaderPolicy.decode B (numbers B columns w s.leg) ∧
    Digits s (coordLabels (roots (W.readers z.1)) z.2) w

theorem live (hb : 4 ≤ B) {W : WindowData (E m) n r g} {y : On xs}
    (put : Placed B W y) : W.valid y := by
  obtain ⟨w,c,h,d⟩ := put
  exact (live_iff _ _).mpr ⟨_,recover_exact _ _ _ _ w 0
    ((W.setup _).valid_packed hb c _ w h (digits _ _ w d))⟩

theorem singleton (hb : 4 ≤ B) (ws : WindowData.Windows (E m) n r g)
    (e : (Σ _ : Selected 0 p, On ys) ↪ On xs)
    (order : ws.Pairwise Outside)
    (put : ∀ W ∈ ws, ∀ w y, Placed B W (e ⟨w,y⟩)) :
    WindowData.independent ws ∧
    ∀ w y, WindowData.allowed ws (e ⟨w,y⟩) :=
  ⟨independent order,fun w y W hw => live hb (put W hw w y)⟩


abbrev Instructions := Fin 3 × Held × (Σ l, Policy ℕ l)

def program (s : Setup a) : Instructions := (s.leg,s.held,⟨s.batches,s.policy⟩)

def applyProgram (j : Instructions) (x : Bits ℕ) :=
  recover j.1 j.2.1 x j.2.2.2 0

def chart (W : WindowData (E m) n r g) (x : On xs) := W.setup (W.part.get x).1

def word (W : WindowData (E m) n r g) (x : On xs) :=
  coordLabels (roots (W.readers (W.part.get x).1)) (W.part.get x).2

def flag (W : WindowData (E m) n r g) (x : On xs) (t i : ℕ) :=
  (chart W x).layout.bits (word W x) t i

/-- A pointwise test for independence. No agreement of matrix entries,
chart names, unused bits, or inactive root labels is necessary. -/
def Stable (W U : WindowData (E m) n r g) :=
  ∀ x z z',
    let i := W.part.put x z
    let j := W.part.put x z'
    program (chart U i) = program (chart U j) ∧
    ∀ t f, (chart U i).frame (word U i) t = some f →
      ∀ k, f.reads (chart U i).leg k → flag U i t k = flag U j t k

theorem Stable.outside {W U : WindowData (E m) n r g} (stable : Stable W U) :
    Outside W U := by
  intro x z z' u hit
  let i := W.part.put x z
  let j := W.part.put x z'
  let s := chart U i
  let q := word U i
  obtain ⟨same,flags⟩ := stable x z z'
  change recover s.leg s.held (s.layout.bits q) s.policy 0 = some u at hit
  obtain ⟨w,ok,rfl⟩ := (recover_iff ..).mp hit
  change applyProgram (program (chart U j)) (flag U j) = _
  rw [← same]
  apply recover_exact _ _ _ _ _ _ (matches_of_branches _ _ _ _ _ _ _ ok ?_)
  apply (branches_iff _ _ _ _ [] 0).mpr
  intro t f hf k hk
  have before := (branches_iff _ _ _ _ [] 0).mp (s.branches_valid q w ok) t f hf k hk
  rw [Nat.zero_add] at before ⊢
  rw [← flags t f ((s.exact_frame q w ok t).trans hf) k hk]
  exact before

theorem independent_of_stable {ws : WindowData.Windows (E m) n r g}
    (order : ws.Pairwise Stable) : WindowData.independent ws :=
  independent (order.imp fun h => Stable.outside h)


open scoped Classical in
theorem unit (hb : 4 ≤ B) (ws : WindowData.Windows (E m) n r g)
    (e : (Σ _ : Selected 0 p, On ys) ↪ On xs)
    (order : ws.Pairwise Stable)
    (put : ∀ W ∈ ws, ∀ w y, Placed B W (e ⟨w,y⟩))
    (w : Selected 0 p) (y : On ys) :
    WindowData.legal ws (MultiTensor.delta (e ⟨w,y⟩)) := by
  have ok := singleton hb ws e (order.imp fun h => Stable.outside h) put
  refine WindowData.legal_of_initial _ ok.1 _ ?_
  intro i hi
  by_cases hit : e ⟨w,y⟩ = i
  · subst i
    exact ok.2 w y
  simp [MultiTensor.delta,hit] at hi

end
end ThinMatmul.ChainRows.Prefix.Machine.Live
