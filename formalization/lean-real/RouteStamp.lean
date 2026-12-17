import RouteSpectators
import RouteTransportCell
import LiveEntry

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
open LiveChart (operator operator_entry)
open BlockVariance (Reader)
open BlockVariance.Reader (Space Word)
open ReaderPolicy (Setup WindowData)
open PackedHistory (History execute)
open Physical (basis)
variable {R : Type} [Lean.Grind.CommRing R] {N : ℕ} {l : List (Reader R N)}
  {X Y : Type} {g : X → ℝ}

theorem zero_term {v : ℕ} (f : Fin v → R) (i : Fin v) (hit : f i = 0) :
    (List.ofFn f).prod = 0 := by
  have vanish (xs : List R) (inX : 0 ∈ xs) : xs.prod = 0 := by
    induction xs with
    | nil => contradiction
    | cons a xs ih =>
      rw [List.prod_cons]
      rcases List.mem_cons.mp inX with eq|mem
      · rw [← eq,Lean.Grind.Semiring.zero_mul]
      rw [ih mem,Lean.Grind.Semiring.mul_zero]
  exact vanish _ (List.mem_ofFn.mpr ⟨i,hit⟩)

namespace Slice
variable {a h}

theorem operator_value (W : WindowData (E m) N s g) (B : Schedule X)
    (t : ℕ) (k : W.X) (history : History (W.setup k).batches)
    (x y : Space (W.readers k))
    (z : Slice a h (W.setup k) ((W.setup k).canonical history) t x y) :
    operator hm W (execute (W.setup k).policy history) B t
        (basis (some (W.part.put k x))) (W.part.put k y) =
      if z.stays then reading a h (K hm) z.cells else 0 := by
  rw [operator_entry hm W B t k history x y,z.layer]
  split
  · exact Transport.reading_map (extension hm).h z.cells (fun i => (z.visit i).rank)
  exact (extension hm).h.zero

end Slice

theorem observeY_layer (old : Input P u w) (new : Output P a u w h)
    (x : InY a) (y : OutY a h) (r t : Fin I) (i k : Y)
    (W : WindowData (E m) N s g) (B : Schedule X) (tick : ℕ)
    (key : W.X) (story : History (W.setup key).batches)
    (out inp : Space (W.readers key))
    (z : Slice a h (W.setup key) ((W.setup key).canonical story) tick out inp)
    (active : matchedY a u w h old new x y z.cells)
    (passive : Same a u w h old new r t i k ↔ z.agrees) :
    ObserveY a u w h old new x y r t i k
      (operator hm W (execute (W.setup key).policy story) B tick
        (basis (some (W.part.put key out))) (W.part.put key inp)) := by
  rw [Slice.operator_value W B tick key story out inp z]
  unfold ObserveY
  split
  · rename_i ok
    obtain ⟨same,fix⟩ := passive.mp ok
    exact ⟨z.cells,active,fix,ite_eq_left same⟩
  · rename_i bad
    split
    · rename_i same
      obtain ⟨l,ne⟩ := Classical.not_forall.mp (show ¬∀ l, (z.cells l).fixed from
        fun fixed => bad (passive.mpr ⟨same,fixed⟩))
      exact zero_term _ l (((z.cells l).valueY u _ _ (active l)).trans (ite_eq_right ne))
    · rfl


theorem observeZ_layer (old : Input P u w) (new : Output P a u w h)
    (x : InZ a) (y : OutZ a h) (r t : Fin I) (i k : Y)
    (W : WindowData (E m) N s g) (B : Schedule X) (tick : ℕ)
    (key : W.X) (story : History (W.setup key).batches)
    (out inp : Space (W.readers key))
    (z : Slice a h (W.setup key) ((W.setup key).canonical story) tick out inp)
    (active : matchedZ a u w h old new x y z.cells)
    (passive : Same a u w h old new r t i k ↔ z.agrees) :
    ObserveZ a u w h old new x y r t i k
      (operator hm W (execute (W.setup key).policy story) B tick
        (basis (some (W.part.put key out))) (W.part.put key inp)) := by
  rw [Slice.operator_value W B tick key story out inp z]
  unfold ObserveZ
  split
  · rename_i ok
    obtain ⟨same,fix⟩ := passive.mp ok
    exact ⟨z.cells,active,fix,ite_eq_left same⟩
  · rename_i bad
    split
    · rename_i same
      obtain ⟨l,ne⟩ := Classical.not_forall.mp (show ¬∀ l, (z.cells l).fixed from
        fun fixed => bad (passive.mpr ⟨same,fixed⟩))
      exact zero_term _ l (((z.cells l).valueZ u _ _ (active l)).trans (ite_eq_right ne))
    · rfl

end
end ThinMatmul.LiveCap.Inventory
