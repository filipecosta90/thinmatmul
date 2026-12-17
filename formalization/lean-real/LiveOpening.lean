import Adaptive
import LiveAxes

/-! Every frame whose dot carries all live root digits can be opened
exactly. The same spare tuple passes to every branch, independently
of the new class and index widths. -/
namespace ThinMatmul.LiveCap.Inventory
open Population (ell r)
open ThinMatmul.Dyadic (level Pair)
open PackedBranch (Job Shapes Dots Plan Layout Pooled returned inputs outputs events events_spec)
open PackedBranch.Parallel (Flow Relabel Frame Method)
open IntegralAlgebra (K)
open IntegralAlgebra.VectorBranch
open Adaptive (cfg)
section
variable {m n d s : ℕ} {hm : 0 < m} {jobs : List Job} {F G : Shapes s}
  {V W D : Dots} {q : Plan s jobs F G} {z : Adaptive} {j : Job}
open PackedBranch.Parallel (capacity cash Split Mark)
open ReaderSwap (Digit rounded width)
open PackedHistory (Rank)
variable {P : Type} {t b c v : ℕ}
open PackedBranch (place)
variable (a : Layout s j) (u : Method (K hm) j) (w : Fin s → ℕ)
  (p : P ≃ Fin b) (e : Input P u w ≃ Fin (V j.batch.held))

def relabel (j : Job) (V : Dots) {c : ℕ} (r : Fin c ≃ Fin (V j.batch.held)) :
    Relabel V (place j.batch V c) := by
  let t (i : Fin 3) : Fin (place j.batch V c i) ≃ Fin (V i) :=
    if hi : i = j.batch.held then
      (finCongr (ite_eq_left hi)).trans (r.trans (finCongr (congrArg V hi.symm)))
    else finCongr (ite_eq_right hi)
  exact ⟨fun i => t i,fun i => (t i).injective⟩

theorem relabel_eq (j : Job) (V : Dots) {c : ℕ} (r : Fin c ≃ Fin (V j.batch.held))
    (x : Fin c) :
    (relabel j V r).send j.batch.held
      (Fin.cast (show c = place j.batch V c j.batch.held by simp [place]) x) = r x := by
  simp [relabel,place]
  exact congrArg r (Fin.ext rfl)

def frame (a : Layout s j) (u : Method (K hm) j) (w : Fin s → ℕ)
    (p : P ≃ Fin b) (e : Input P u w ≃ Fin (V j.batch.held)) : Frame (K hm) j V where
  method := u
  widths := active a w
  Q := Q a u w b
  openAt := relabel j V ((enter a u w p).symm.trans e)

include p e in
theorem full : Q a u w b * u.cost (active a w) = V j.batch.held := by
  have h := Fintype.card_congr ((enter a u w p).symm.trans e)
  simpa only [Fintype.card_fin] using h

theorem frame_tag (r : P) (d : Fin s → Glyph u) (x : Fields w) :
    let f := frame a u w p e
    f.openAt.send j.batch.held (Fin.cast f.entry_eq.symm
      (Copies.combine
        (passive a u w p (r,fun i => (d (a.split.pos (.inr i)),x (a.split.pos (.inr i)))))
        (take a u w (fun i => (d (a.position i),x (a.position i)))))) = e (r,d,x) := by
  dsimp only
  exact (relabel_eq j V ((enter a u w p).symm.trans e) (enter a u w p (r,d,x))).trans
    (congrArg e ((enter a u w p).symm_apply_apply (r,d,x)))

theorem funded (hn : 513 ≤ n) (few : s ≤ 2*n^5) (small : j.p+1 ≤ n^2)
    (low : ∀ i, n^91 ≤ w i) (h : Rank j.batch) :
    Pays n j V ((frame a u w p e).leave a h) := by
  apply pays hn few small a _ (fun i => low (a.position i))
  change n^74 * (V j.batch.held-Q a u w b*u.cost (active a w)) ≤ V j.batch.held
  rw [full a u w p e,Nat.sub_self,Nat.mul_zero]
  exact Nat.zero_le _

def result (h : Rank j.batch) :
    Output P a u w h ≃ Fin ((frame a u w p e).leave a h j.batch.held) :=
  (leave a u w h p).trans (finCongr (by
    simp only [frame,Frame.leave,place,ite_true]))

theorem result_tag (h : Rank j.batch) (r : P) (d : Fin a.t → Glyph u)
    (y : Class a u h) (x : Fields (exitWidths a u w h)) :
    (result a u w p e h ((r,d,y),x)).val =
      (Copies.combine (passive a u w p (r,fun i => (d i,(divide a u w h x).2 i)))
        (give a u w h (fun i => (y i,(divide a u w h x).1 i)))).val := rfl

end
end ThinMatmul.LiveCap.Inventory
