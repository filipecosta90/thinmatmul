import RouteKeys
namespace ThinMatmul.LiveCap.Inventory
open PackedBranch (Job Shapes Dots Plan Layout dotU dotW config)
open PackedBranch.Parallel.Test (Raw)
open IntegralAlgebra (K)
open PackedHistory (Rank)
open PackedBranch.Parallel
open scoped Classical
noncomputable section
variable {m n d s : ℕ} {hm : 0 < m} {j : Job}
  {V : Dots} {P : Type} {I b : ℕ}
  (a : Layout s j) (u : Method (K hm) j) (w : Fin s → ℕ)
  (p : P ≃ Fin b) (e : Input P u w ≃ Fin (V j.batch.held)) (h : Rank j.batch)

open IntegralAlgebra (E extension)
open LiveChart (operator operator_entry operator_off operator_linear)
open BlockVariance.Reader (Space)
open ReaderPolicy (WindowData)
open PackedHistory (History execute)
open Physical (basis Step Separate)
variable {X Y : Type} {N : ℕ} {g : X → ℝ}
  {τ : Stamp} {σ : RunClock.Config}
  (W : WindowData (E m) N s g) (v : List (List ℕ)) (B : Schedule X) (tick : ℕ)

def CheckY (old : Input P u w) (new : Output P a u w h)
    (x : InY a) (y : OutY a h) (r t : Fin I) (i k : Y) (out inp : X) : Prop :=
  (∃ (key : W.X) (story : History (W.setup key).batches),
    v = execute (W.setup key).policy story ∧
    ∃ (xo xi : Space (W.readers key)),
      out = W.part.put key xo ∧ inp = W.part.put key xi ∧
      ∃ z : Slice a h (W.setup key) ((W.setup key).canonical story) tick xo xi,
        matchedY a u w h old new x y z.cells ∧
          (Same a u w h old new r t i k ↔ z.agrees)) ∨
  ((W.part.get out).1 ≠ (W.part.get inp).1 ∧
    (Same a u w h old new r t i k → ¬CongruentY a h x y))

theorem lookupY (side : j.batch.held = if j.sw then 1 else 2)
    (matched : Match σ τ u) (exact : ExactMethod u)
    (old : Input P u w) (new : Output P a u w h)
    (x : InY a) (y : OutY a h) (r t : Fin I) (i k : Y) (out inp : X)
    (ok : CheckY a u w h W v tick old new x y r t i k out inp) :
    operator hm W v B tick (basis (some out)) inp =
    if Same a u w h old new r t i k then
       (List.ofFn (localY a u w h old new x y)).prod else 0 := by
  rcases ok with ⟨key,story,rfl,xo,xi,rfl,rfl,z,active,passive⟩|⟨ne,apart⟩
  · exact observeY a u w h old new x y r t i k _
      (observeY_layer a u w h old new x y r t i k W B tick key story xo xi z active passive)
  · have zero := operator_off hm W v B tick _ _ ne (W.part.get out).2 (W.part.get inp).2
    rw [W.part.right,W.part.right] at zero
    rw [zero]
    split
    · rename_i keep
      symm
      exact Classical.byContradiction fun nz =>
        apart keep (sumY a u w h side matched exact old new x y nz)
    rfl

def InspectY
    (addr : (config I V a.start).X → Option X)
    (q : (config I ((frame a u w p e).leave a h) (a.next h)).X → Option X) : Prop :=
  ∀ (old : Input P u w) (new : Output P a u w h) (x : InY a) (y : OutY a h)
    (r t : Fin I) (i k : (rest a u w p e).Y),
    i ∈ (rest a u w p e).ys → k ∈ (rest a u w p e).ys →
    ∀ j₀ ∈ Flow.rows I V a.start,
    ∀ z ∈ Flow.rows I ((frame a u w p e).leave a h) (a.next h),
    Test.raw j₀ = Test.turned j.sw (r.val,(e old).val,i.1.val,
      a.split.join (fun l => (x l).val) i.2) →
    Test.raw z = Test.turned j.sw (t.val,(result a u w p e h new).val,k.1.val,
      a.split.join (fun l => (y l).val) k.2) →
    ∀ inp, addr j₀ = some inp → ∃ out, q z = some out ∧
      CheckY a u w h W v tick old new x y r t i k out inp

theorem layer_stepY (side : j.batch.held = if j.sw then 1 else 2)
    (matched : Match σ τ u) (exact : ExactMethod u)
    (addr : (config I V a.start).X → Option X)
    (q : (config I ((frame a u w p e).leave a h) (a.next h)).X → Option X)
    (sep : Separate (Flow.rows I V a.start) addr)
    (off : ∀ z ∈ Flow.rows I ((frame a u w p e).leave a h) (a.next h),
      ∀ b, (∀ j₀ ∈ Flow.rows I V a.start, addr j₀ ≠ some b) →
        operator hm W v B tick (basis (q z)) b = 0)
    (onRows : InspectY a u w p e h W v tick addr q) :
    Step (Flow.rows I V a.start) (Flow.rows I ((frame a u w p e).leave a h) (a.next h))
      addr q (Test.entry (frame a u w p e) I a h) (operator hm W v B tick) := by
  refine Physical.at_points (operator_linear ..) (Flow.nd ..) sep ?_ off
  intro z hz m₀ hv b hit
  obtain ⟨old,new,x,y,r,t,i,k,hi,hk,src,dst,mx⟩ :=
    allY a u w p e h side m₀ hv z hz
  obtain ⟨out,read,seen⟩ := onRows old new x y r t i k hi hk m₀ hv z hz src dst b hit
  rw [mx,tested _ _ _ _ _ (same_test a u w p h old new r t i k),read]
  exact lookupY a u w h W v B tick side matched exact old new x y r t i k out b seen


def CheckZ (old : Input P u w) (new : Output P a u w h)
    (x : InZ a) (y : OutZ a h) (r t : Fin I) (i k : Y) (out inp : X) : Prop :=
  (∃ (key : W.X) (story : History (W.setup key).batches),
    v = execute (W.setup key).policy story ∧
    ∃ (xo xi : Space (W.readers key)),
      out = W.part.put key xo ∧ inp = W.part.put key xi ∧
      ∃ z : Slice a h (W.setup key) ((W.setup key).canonical story) tick xo xi,
        matchedZ a u w h old new x y z.cells ∧
          (Same a u w h old new r t i k ↔ z.agrees)) ∨
  ((W.part.get out).1 ≠ (W.part.get inp).1 ∧
    (Same a u w h old new r t i k → ¬CongruentZ a h x y))

theorem lookupZ (side : j.batch.held = if j.sw then 2 else 1)
    (matched : Match σ τ u) (exact : ExactMethod u)
    (old : Input P u w) (new : Output P a u w h)
    (x : InZ a) (y : OutZ a h) (r t : Fin I) (i k : Y) (out inp : X)
    (ok : CheckZ a u w h W v tick old new x y r t i k out inp) :
    operator hm W v B tick (basis (some out)) inp =
    if Same a u w h old new r t i k then
       (List.ofFn (localZ a u w h old new x y)).prod else 0 := by
  rcases ok with ⟨key,story,rfl,xo,xi,rfl,rfl,z,active,passive⟩|⟨ne,apart⟩
  · exact observeZ a u w h old new x y r t i k _
      (observeZ_layer a u w h old new x y r t i k W B tick key story xo xi z active passive)
  · have zero := operator_off hm W v B tick _ _ ne (W.part.get out).2 (W.part.get inp).2
    rw [W.part.right,W.part.right] at zero
    rw [zero]
    split
    · rename_i keep
      symm
      exact Classical.byContradiction fun nz =>
        apart keep (sumZ a u w h side matched exact old new x y nz)
    rfl

def InspectZ
    (addr : (config I V a.start).X → Option X)
    (q : (config I ((frame a u w p e).leave a h) (a.next h)).X → Option X) : Prop :=
  ∀ (old : Input P u w) (new : Output P a u w h) (x : InZ a) (y : OutZ a h)
    (r t : Fin I) (i k : (rest a u w p e).Z),
    i ∈ (rest a u w p e).zs → k ∈ (rest a u w p e).zs →
    ∀ j₀ ∈ Flow.rows I V a.start,
    ∀ z ∈ Flow.rows I ((frame a u w p e).leave a h) (a.next h),
    Test.raw j₀ = Test.turned j.sw (r.val,i.1.val,(e old).val,
      a.split.join (fun l => (x l).val) i.2) →
    Test.raw z = Test.turned j.sw (t.val,k.1.val,(result a u w p e h new).val,
      a.split.join (fun l => (y l).val) k.2) →
    ∀ inp, addr j₀ = some inp → ∃ out, q z = some out ∧
      CheckZ a u w h W v tick old new x y r t i k out inp

theorem layer_stepZ (side : j.batch.held = if j.sw then 2 else 1)
    (matched : Match σ τ u) (exact : ExactMethod u)
    (addr : (config I V a.start).X → Option X)
    (q : (config I ((frame a u w p e).leave a h) (a.next h)).X → Option X)
    (sep : Separate (Flow.rows I V a.start) addr)
    (off : ∀ z ∈ Flow.rows I ((frame a u w p e).leave a h) (a.next h),
      ∀ b, (∀ j₀ ∈ Flow.rows I V a.start, addr j₀ ≠ some b) →
        operator hm W v B tick (basis (q z)) b = 0)
    (onRows : InspectZ a u w p e h W v tick addr q) :
    Step (Flow.rows I V a.start) (Flow.rows I ((frame a u w p e).leave a h) (a.next h))
      addr q (Test.entry (frame a u w p e) I a h) (operator hm W v B tick) := by
  refine Physical.at_points (operator_linear ..) (Flow.nd ..) sep ?_ off
  intro z hz m₀ hv b hit
  obtain ⟨old,new,x,y,r,t,i,k,hi,hk,src,dst,mx⟩ :=
    allZ a u w p e h side m₀ hv z hz
  obtain ⟨out,read,seen⟩ := onRows old new x y r t i k hi hk m₀ hv z hz src dst b hit
  rw [mx,tested _ _ _ _ _ (same_test a u w p h old new r t i k),read]
  exact lookupZ a u w h W v B tick side matched exact old new x y r t i k out b seen

end
end ThinMatmul.LiveCap.Inventory
