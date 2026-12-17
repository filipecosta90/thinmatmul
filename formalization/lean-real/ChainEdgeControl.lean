import ChainEdgeReset

/-!
# Entry tests on the selected split suffice

A chart fixes all but one digit. Restricting to that slice just extends
its input by zero. The active part of each previous action is either
one of the selected diagonal matrices or an identity, so no separate
height tests for the chart data are needed.
-/
namespace ThinMatmul.ChainRows.Prefix.Machine.Edge
open IntegralAlgebra WindowShear BlockVariance.Reader
open ReaderPolicy (WindowData)
open scoped Classical
noncomputable section
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m n r b k u P B h : ℕ} {S X T : Type} {I : X → Type} {g : T → ℝ}
  {a d : BlockVariance.Reader (E m) n} {l : List (BlockVariance.Reader (E m) n)}
local instance (a : BlockVariance.Reader (E m) n) :
    DecidableEq (Sigma (Window.Point a.shape)) := a.eq

theorem Entries.get {f : SpareCopies.Op (E m) S} (h : Entries b f) [DecidableEq S]
    (i j : S) : Small b (f (Layer.delta i) j) := by
  have e := h i j
  convert e using 4

theorem Entries.of {f : SpareCopies.Op (E m) S} [DecidableEq S]
    (h : ∀ i j, Small b (f (Layer.delta i) j)) : Entries b f := by
  intro i j
  convert h i j using 4

theorem identity (b : ℕ) (S : Type) : Entries b (id : SpareCopies.Op (E m) S) :=
  fun i j => weaken ((Cost.id m S).entry i j) (Nat.zero_le _)

theorem coeff_one (b : ℕ) (I : X → Type) : Coeffs b (Window.unit (E m) I) :=
  fun x => ⟨identity b (I x),identity b (I x)⟩

theorem matrix_one (b : ℕ) (l : List (Root (E m) P)) :
    MatrixBits b l (tensorUnit l) := by
  induction l with
  | nil => trivial
  | cons a l ih => exact ⟨coeff_one b a.I, ih⟩

theorem choose {a : Root (E m) P} {l : List (Root (E m) P)} (i : Site a l)
    {F : Window.Diagonal (E m) a.I} (h : Coeffs b F) :
    MatrixBits b l (i.choice F) := by
  induction i with
  | @here l => exact ⟨h,matrix_one b l⟩
  | later r i ih => exact ⟨coeff_one b r.I,ih⟩

def LocalBits (b : ℕ) (s : Split a) :=
  Entries b s.map ∧ ∀ x, Entries b (s.diag x).g

theorem LocalBits.diag {s : Split a} (h : LocalBits b s) : Coeffs b s.diag := by
  intro x
  refine ⟨?_,h.2 x⟩
  apply Entries.of
  intro i j
  have t := h.1.get ⟨x,i⟩ ⟨x,j⟩
  rw [s.agrees ⟨x,j⟩ ⟨x,i⟩ rfl] at t
  change Small b ((s.diag x).f (Window.part (Layer.delta ⟨x,i⟩) x) j) at t
  have e : Window.part (I := Window.Point a.shape) (Layer.delta (K:=E m) ⟨x,i⟩) x =
      Layer.delta i := by
    funext z
    simp [Window.part,Layer.delta]
  rw [e] at t
  exact t

theorem LocalBits.spill {s : Split a} (h : LocalBits b s) :
    Entries b (s.move a.large).spill := by
  apply Entries.of
  intro i j
  change Small b (s.map (Layer.delta i) j - (Window.onParts s.diag).f (Layer.delta i) j)
  by_cases e : i.fst = j.fst
  · rw [s.agrees _ _ e,show ∀ y : E m, y - y = 0 by intro y; grind]
    exact Height.zero _ _
  have miss : Window.part (Layer.delta (K:=E m) i) j.1 = fun _ => 0 := by
    funext z
    apply ite_eq_right
    intro t
    have eq := congrArg Sigma.fst t.symm
    exact e eq
  change Small b (s.map (Layer.delta i) j -
    (s.diag j.fst).f (Window.part (Layer.delta i) j.1) j.snd)
  rw [miss,(s.diag j.fst).lf.zero,show ∀ y : E m, y - 0 = y by intro y; grind]
  exact h.1.get _ _

theorem slice (keep : X → Prop) [DecidablePred keep]
    {f : SpareCopies.Op (E m) (Sigma I)} (hf : Entries b f) :
    Entries b (fun v => f (Window.Slice.extend keep v) ∘ Window.Slice.embed keep) := by
  apply Entries.of
  intro i j
  have e : Window.Slice.extend keep (Layer.delta (K:=E m) i) =
      Layer.delta (Window.Slice.embed keep i) := by
    funext x
    obtain ⟨⟨y,hy⟩,z⟩ := i
    obtain ⟨t,v⟩ := x
    by_cases eq : t = y
    · subst t; simp [Window.Slice.extend,Window.Slice.embed,Layer.delta,hy]
    simp [Window.Slice.extend,Window.Slice.embed,Layer.delta,eq]
  simp only [e,Function.comp_apply]
  exact hf.get _ _

theorem factor (i : Cursor a l) (k : Fin a.m) (q : Word l) (s : Split a) (eq : s.k = k)
    (j : Cursor d l) (z : Word l → Split d)
    (fix : i.index ≠ j.index → ∀ x, i.Agrees k q x → z (i.replace q x) = z q)
    (h : ∀ t, LocalBits b (z t)) :
    Coeffs b (i.factor k q s eq j z fix).D := by
  by_cases e : i.index = j.index
  · have da : d = a := (i.equal j e).elim (fun p _ => p)
    subst d
    have ji : j = i := by obtain ⟨he,v⟩ := i.equal j e; exact v
    subst j
    simp only [Cursor.factor, ↓reduceDIte]
    exact fun x => (h (i.replace q x.val)).diag x.val
  unfold Cursor.factor
  rw [dite_eq_right e]
  exact coeff_one b (i.Part k q)

variable {c : Control l}
def Selected (b : ℕ) (c : Control l) := ∀ e q, LocalBits b (c.select e q)

theorem past_bits (h : Selected b c) (e : Event l) (q : Word l)
    (r : List (Event l)) (early : ∀ f ∈ r, c.time f ≤ c.time e) :
    Factors b (c.past e q r early) := by
  induction r with
  | nil => trivial
  | cons f r ih =>
    rw [Control.past]
    exact ⟨factor _ _ _ _ _ _ _ _ (h f),ih _⟩

theorem view_bits (h : Selected b c) (e : Event l) (r : List (Event l))
    (early : ∀ f ∈ r, c.time f ≤ c.time e) (s : Space l) :
    ViewBits b (c.view e r early s) := by
  let q := coordLabels (roots l) s
  exact ⟨past_bits h e q r early, fun x => (h e q).diag x.val,
    slice (e.atRoot.Agrees e.digit q) (h e q).spill⟩

theorem transport {S : Type} {R : S → S → Prop} {Q : ℕ}
    {r p : List (SpareCopies.Op (E m) S)} {w : List (Window.Action (E m) S)}
    (e : r = p) (he : Window.Sequence P Q R r w = Window.Sequence P Q R p w)
    {s : Window.Sequence P Q R r w} (h : Views b s) :
    Views b (Eq.mp he s) := by
  subst p
  exact h

theorem sequence (h : Selected b c) (r w : List (Event l))
    (early : ∀ a ∈ r, ∀ d ∈ w, c.time a ≤ c.time d) (order : c.Ordered w) :
    Views b (c.sequence r w early order) := by
  induction w generalizing r with
  | nil => trivial
  | cons e w ih =>
    rw [Control.sequence]
    refine And.intro (view_bits h e r _) ?_
    exact transport (List.map_append (f:=c.diag) (l₁:=r) (l₂:=[e])) _ (ih (r ++ [e]) _ _)

theorem components (h : Selected b c) (w : List (Event l)) (order : c.Ordered w) :
    Components b (c.stage w order) := by
  refine ⟨?_,sequence h _ _ _ _⟩
  intro D hd x
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp hd
  exact choose e.atRoot.site (h e x).diag

theorem split_bits (hm : 0 < m) (hn : 2 ≤ n) (order : m ≤ 2^k)
    (size : n^5*n^192 ≤ 2^u) (h : ℕ) (ws : WindowData.Windows (E m) n r g)
    (small : ∀ W ∈ ws, ∀ x, Selected b (W.setup x).control)
    (room : ∀ W ∈ ws, bill h W.reset.moves b k u ≤ B) :
    ∀ f ∈ (tape h hn ws).steps, EdgeBits m B f :=
  bits hm hn order size h ws (fun W hW x => components (small W hW x) _ _) room

end
end ThinMatmul.ChainRows.Prefix.Machine.Edge
