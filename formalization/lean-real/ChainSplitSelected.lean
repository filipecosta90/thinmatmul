import ChainSplitShape

/-! Every selected split of a residue control meets the n^6-bit test.
This includes active positions, rounded tails and skipped splits. -/
namespace ThinMatmul.ChainRows.Prefix.Machine.Edge.SplitHeight
open IntegralAlgebra ReaderSwap ReaderResidue
open BlockVariance.Reader
open scoped Classical
variable {m n t : ℕ} {D : Digits n t} {k : Fin t}
    {P : D.Labels → Shape n}

theorem site (hn : 513 ≤ n) (a : Active D k) (x : D.Labels) :
    Duo (n^6) (a.site.diag (E m) x) :=
  reader hn (D.small k) _ _ (D.pos k) a.site.positive a.shape a.site.div a.site.len _

theorem fiber_diag (hn : 513 ≤ n) (f : Fiber D k P) (x : D.Labels) :
    Duo (n^6) (f.diag (E m) x) := by
  cases h : f.pick x with
  | none =>
    rw [f.diag_none x h]
    exact ⟨identity _ _,identity _ _⟩
  | some a =>
    rw [f.diag_pick x a h]
    exact (site hn a x).lift _

theorem fiber_spill (hn : 513 ≤ n) (f : Fiber D k P) :
    Entries (n^6) (f.spill (K := E m)) := by
  apply Entries.of
  intro i z
  cases h : f.pick z.1 with
  | none =>
    rw [f.spill_none _ _ h]
    exact Height.zero _ _
  | some a =>
    rw [f.spill_pick _ _ _ h]
    cases e : (f.chart z.1 a h).get z.2 with
    | none => exact Height.zero _ _
    | some j =>
      let y : Site.Place D a.shape := ⟨z.1,j⟩
      change Small _ (a.site.spill (f.gather z.1 a h (Layer.delta i)) y)
      unfold Site.spill
      split
      · refine Height.weaken (offH hn (D.small k) (D.pos k) _ ?_ _) Nat.lt_two_pow_self.le
        intro r
        simp only [Fiber.gather]
        split
        · exact bit_delta _ _
        exact .inl rfl
      exact Height.zero _ _

theorem fiber_entries (hn : 513 ≤ n) (f : Fiber D k P) :
    Entries (n^6) (f.action (K := E m)) := by
  apply Entries.of
  intro i j
  by_cases eq : i.1 = j.1
  · rw [f.agrees j i eq]
    obtain ⟨x,i⟩ := i
    obtain ⟨y,j⟩ := j
    change x = y at eq
    subst y
    have same : Window.part (I := Window.Point P) (Layer.delta (K:=E m) ⟨x,i⟩) x =
        Layer.delta i := by
      funext v
      simp [Window.part,Layer.delta]
    change Small _ ((f.diag (E m) x).f (Window.part (Layer.delta ⟨x,i⟩) x) j)
    rw [same]
    exact (fiber_diag hn f x).1.get _ _
  · have miss : Window.part (I := Window.Point P) (Layer.delta (K:=E m) i) j.1 = fun _ => 0 := by
      funext v
      apply ite_eq_right
      intro h
      have eh := congrArg Sigma.fst h.symm
      exact eq eh
    change Small _ ((f.diag (E m) j.1).f (Window.part (Layer.delta i) j.1) j.2 +
      f.spill (Layer.delta i) j)
    rw [miss,(f.diag (E m) j.1).lf.zero,Lean.Grind.AddCommMonoid.zero_add]
    exact (fiber_spill hn f).get _ _

theorem selected {l : List (BlockVariance.Reader (E m) n)} (hn : 513 ≤ n)
    (s : ReaderPolicy.Setup l) : Selected (n^6) s.control := by
  intro e q
  let f := (s.rounds e.atRoot e.digit q).fiber
  exact ⟨fiber_entries hn f,fun x => (fiber_diag hn f x).2⟩

end ThinMatmul.ChainRows.Prefix.Machine.Edge.SplitHeight
