import ChainEdgeShear

/-!
# Bit cost across arbitrary changes of window charts

The hypotheses concern only single, unpowered matrices and their
inverses, plus the spill entries of the active split. The maximum is
taken over windows, never summed over the sequence.
-/
namespace ThinMatmul.ChainRows.Prefix.Machine.Edge
open IntegralAlgebra WindowPower WindowShear BlockVariance.Reader
open ReaderPolicy (WindowData)
noncomputable section
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m n r b k u P B h : ℕ} {S X T : Type} {I : X → Type} {g : T → ℝ}

def Components (b : ℕ) {l : List (BlockVariance.Reader (E m) n)} (a : Stage l) :=
  (∀ D ∈ a.matrices, ∀ x, MatrixBits b (roots l) (D x)) ∧ Views b a.views

/-- The shear charge concerns powers of the diagonal product. A correction
uses one prefix of the same length on either side of the active map. -/
def bill (h t b k u : ℕ) := max (h+1) 2 * t * (b+2*k+u)

theorem stage_bits (hm : 0 < m) (hn : 2 ≤ n) (order : m ≤ 2^k)
    (size : n^5*n^192 ≤ 2^u) (bias : Layer.Bias ℝ) (h : ℕ)
    {l : List (BlockVariance.Reader (E m) n)} (a : Stage l) (small : Components b a) :
    ∀ f ∈ (Tape.ofChunk (a.compile bias h hn)).steps,
      EdgeBits m (bill h a.actions.length b k u) f := by
  have narrow := (Window.Split.fit hn).trans size
  have len : a.matrices.length = a.actions.length := by
    simpa only [List.length_map] using (congrArg List.length a.diag).symm
  rw [Tape.chunk_steps,Stage.compile,chunk_steps]
  intro f hf z
  rcases List.mem_append.mp hf with hit|hit
  · have a₀ := shears bias h (product hm order narrow small.1) (Window.Split.fit hn) f hit z
    apply RowBits.weaken a₀
    rw [bill,len,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_left _ _))
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hit
  let p := SpareCopies.unpack (h+1) (factors (roots l)) z
  have cr := corrections hm order narrow size small.2 d hd p.2
  apply RowBits.map
  apply RowBits.weaken cr
  rw [List.length_nil,Nat.zero_add,bill]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right _ _))

theorem bundle_bits {p : Partition T I} (z : Bundle (E m) P g p)
    (small : ∀ x, ∀ f ∈ (z.localRun x).steps, EdgeBits m B f) :
    ∀ f ∈ z.tape.steps, EdgeBits m B f := by
  intro f hf i
  obtain ⟨F,hF,rfl⟩ := List.mem_map.mp hf
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hF
  let x := (p.get i).1
  exact RowBits.map (small x _ (List.getElem_mem _ ) (p.get i).2) (p.put x)

theorem reset_bits (hm : 0 < m) (hn : 2 ≤ n) (order : m ≤ 2^k)
    (size : n^5*n^192 ≤ 2^u) (bias : Layer.Bias ℝ) (h : ℕ)
    (z : Reset (E m) n r g) (small : ∀ x, Components b (z.stage x))
    (room : bill h z.moves b k u ≤ B) :
    ∀ f ∈ (z.tape bias h hn).steps, EdgeBits m B f := by
  apply bundle_bits (z.bundle bias h hn)
  intro x f hf i
  apply RowBits.weaken (stage_bits hm hn order size bias h (z.stage x) (small x) f hf i)
  rw [z.together]
  exact room

/-- Sufficient component tests for the exact bits field in Machine.Charts. -/
theorem bits (hm : 0 < m) (hn : 2 ≤ n) (order : m ≤ 2^k)
    (size : n^5*n^192 ≤ 2^u) (h : ℕ) (ws : WindowData.Windows (E m) n r g)
    (small : ∀ W ∈ ws, ∀ x, Components b (W.stage x))
    (room : ∀ W ∈ ws, bill h W.reset.moves b k u ≤ B) :
    ∀ f ∈ (tape h hn ws).steps, EdgeBits m B f := by
  induction ws with
  | nil => intro _ hf; contradiction
  | cons z ws ih =>
    intro f hf
    rcases List.mem_append.mp hf with hit|hit
    · exact reset_bits hm hn order size Layer.fieldBias h z.reset
        (small z List.mem_cons_self) (room z List.mem_cons_self) f hit
    exact ih (fun w hw => small w (List.mem_cons_of_mem _ hw))
      (fun w hw => room w (List.mem_cons_of_mem _ hw)) f hit

end
end ThinMatmul.ChainRows.Prefix.Machine.Edge
