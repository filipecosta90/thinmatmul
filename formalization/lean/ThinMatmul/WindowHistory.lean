import ThinMatmul.WindowTensorTrace
import ThinMatmul.ReaderPolicyActive

/-!
# One tensor per prescribed history

Unreserved positions and skipped classes can vary among the columns
of one history. We need only the earlier active classes to agree.
The witness for the selector can change with the row, and neither
the input nor an intermediate vector has to be a pure tensor.
-/
namespace ThinMatmul.ReaderPolicy.Setup
open Lean.Grind BlockVariance BlockVariance.Reader WindowShear SpareCopies
universe u
variable {K : Type u} [CommRing K] {N : Nat} {l : List (Reader K N)}
    (s : Setup l) (w : PackedHistory.History s.batches)
local instance (a : Reader K N) : DecidableEq (Sigma (Window.Point a.shape)) := a.eq

def Supports (v : Vec K (Space l)) :=
  ∀ z, v z ≠ 0 → s.Valid (coordLabels (roots l) z) w

def Reached (e : Event l) (q : Word l) :=
  s.Aligned e.atRoot e.digit (e.atRoot.label q) w ∧
  ∃ p, s.Valid p w ∧ s.control.select e q = s.control.select e p

def Tracks (e : Event l) (v : Vec K (Space l)) :=
  ∀ z, v z ≠ 0 → s.Reached w e (coordLabels (roots l) z)

theorem starts (e : Event l) (v : Vec K (Space l)) (h : s.Supports w v) :
    s.Tracks w e v := fun z hn =>
  ⟨s.aligned _ _ _ w (h z hn),_,h z hn,rfl⟩

theorem tracks_one (e f : Event l) (early : s.control.time f ≤ s.control.time e)
    (d : Word l → Split e.root) (hk : ∀ q, (d q).k = e.digit)
    (v : Vec K (Space l)) (h : s.Tracks w f v) :
    s.Tracks w f ((e.atRoot.action d).full v) := by
  intro z nz
  obtain ⟨x,agree,n⟩ := e.atRoot.predecessor d e.digit hk v z nz
  have eq := h _ n
  rw [e.atRoot.put_label] at eq
  obtain ⟨align,p,valid,same⟩ := eq
  exact ⟨s.aligned_change _ _ _ _ _ _ w agree early align,p,valid,
    (s.control.stable e f early _ _ agree).symm.trans same⟩

theorem tracks_list (es : List (Event l)) (f : Event l)
    (early : ∀ e ∈ es, s.control.time f ≤ s.control.time e)
    (v : Vec K (Space l)) (h : s.Supports w v) :
    s.Tracks w f (s.control.product es v) := by
  induction es with
  | nil => exact s.starts w f v h
  | cons e es ih =>
    exact s.tracks_one w e f (early _ List.mem_cons_self) _ (s.control.on_digit e) _
      (ih fun a ha => early a (List.mem_cons_of_mem _ ha))

private theorem at_row (e : Event l) (q : Word l) (valid : s.Valid q w)
    (v : Vec K (Space l)) (z : Space l) (h : s.Reached w e (coordLabels (roots l) z)) :
    (s.control.action e).full v z = s.control.fixed q e v z := by
  obtain ⟨align,p,good,same⟩ := h
  simp only [Control.action,Control.fixed,Cursor.action,same]
  rw [← e.atRoot.read_label] at align
  exact s.same_row _ _ p q w good valid _ align _ _

theorem at_event (e : Event l) (q : Word l) (valid : s.Valid q w)
    (v : Vec K (Space l)) (h : s.Tracks w e v) :
    (s.control.action e).full v = s.control.fixed q e v := by
  funext z
  by_cases ok : s.Reached w e (coordLabels (roots l) z)
  · exact s.at_row w e q valid v z ok
  have left := s.tracks_one w e e (Nat.le_refl _) _ (s.control.on_digit e) v h
  have right := s.tracks_one w e e (Nat.le_refl _) (fun _ => s.control.select e q)
    (fun _ => s.control.on_digit e q) v h
  exact Eq.trans (b := 0) (Classical.byContradiction fun n => ok (left z n))
    (Classical.byContradiction fun n => ok (right z n)).symm

theorem history_product (es : List (Event l)) (ord : s.control.Ordered es)
    (q : Word l) (valid : s.Valid q w) (v : Vec K (Space l)) (h : s.Supports w v) :
    s.control.product es v = s.control.frozen q es v := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨early,ord⟩ := List.pairwise_cons.mp ord
    change (s.control.action e).full (s.control.product es v) =
      s.control.fixed q e (s.control.frozen q es v)
    rw [s.at_event w e q valid _ (s.tracks_list w es e early v h),ih ord]

theorem history_tensor (q : Word l) (valid : s.Valid q w)
    (v : Vec K (Space l)) (h : s.Supports w v) :
    s.control.product s.control.calendar v = Maps.tensor l (s.control.byRoot q) v := by
  rw [s.history_product w _ s.control.ordered q valid v h,s.control.calendar_tensor]

end ThinMatmul.ReaderPolicy.Setup
