import ChainRouteWindow
import ThinMatmul.ReaderPolicyRoomProduct
import ThinMatmul.RunClockWindow

/-! Returned positions are the Cartesian product of the retained charts.
    Keeping the label word with the positions makes their addresses injective. -/
namespace ThinMatmul.ReaderPolicy
open Lean.Grind BlockVariance BlockVariance.Reader ReaderResidue WindowShear
universe u
variable {K : Type u} [CommRing K] {N : Nat}
    {l : List (Reader K N)} {a : Reader K N}

namespace Charts

def Returned : {l : List (Reader K N)} → (q : Word l) → Charts q → Type
  | [],_,_ => Unit
  | _::_,q,z => (z .here).now.Point × Returned q.2 (tail z)

def rows : {l : List (Reader K N)} → (q : Word l) → (z : Charts q) → Schedule (Returned q z)
  | [],_,_ => ⟨[()], fun _ => List.mem_singleton.mpr rfl⟩
  | _::_,q,z => (z .here).now.schedule.pair (rows q.2 (tail z))

theorem rows_nd (q : Word l) (z : Charts q) : (rows q z).entries.Nodup := by
  induction l with
  | nil => exact (show [()].Nodup by simp)
  | cons a l ih => exact Dense.distinct_pair _ _ (z .here).now.schedule_nd (ih q.2 (tail z))

theorem rows_size (q : Word l) (z : Charts q) : (rows q z).size = kept q z := by
  induction l with
  | nil => rfl
  | cons a l ih => exact (Schedule.size_pair (z .here).now.schedule (rows q.2 (tail z))).trans (congrArg ((z .here).now.schedule.size * ·) (ih q.2 (tail z)))

def land : {l : List (Reader K N)} → (q : Word l) → (z : Charts q) → Returned q z → Space l
  | [],_,_,_ => ()
  | _::_,q,z,t => (⟨q.1,(z .here).chart.put t.1⟩, land q.2 (tail z) t.2)

theorem labels (q : Word l) (z : Charts q) (t : Returned q z) :
    coordLabels (roots l) (land q z t) = q := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (fun y => (q.1,y)) (ih q.2 (tail z) t.2)

theorem land_inj (q : Word l) (z : Charts q) (t u : Returned q z)
    (e : land q z t = land q z u) : t = u := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨h,g⟩ := Prod.mk.inj e
    exact Prod.ext ((z .here).chart.put_inj _ _ (eq_of_heq (Sigma.mk.inj h).2))
      (ih q.2 (tail z) _ _ g)

def get : {l : List (Reader K N)} → {a : Reader K N} → (q : Word l) → (z : Charts q) →
    Returned q z → (i : Cursor a l) → (z i).now.Point
  | _,_,_,_,t,.here => t.1
  | _,_,q,z,t,.later _ i => get q.2 (tail z) t.2 i

theorem read_land (q : Word l) (z : Charts q) (t : Returned q z) (i : Cursor a l) :
    i.read (land q z t) = ⟨i.label q, (z i).chart.put (get q z t i)⟩ := by
  induction i with
  | here => rfl
  | later b i ih => exact ih q.2 (tail z) t.2

def assemble : {l : List (Reader K N)} → (q : Word l) → (z : Charts q) →
    (∀ {a}, (i : Cursor a l) → (z i).now.Point) → Returned q z
  | [],_,_,_ => ()
  | _::_,q,z,f => (f .here,assemble q.2 (tail z) (fun i => f (.later _ i)))

theorem get_assemble (q : Word l) (z : Charts q)
    (f : ∀ {a}, (i : Cursor a l) → (z i).now.Point) (i : Cursor a l) :
    get q z (assemble q z f) i = f i := by
  induction i with
  | here => rfl
  | later b i ih => exact ih q.2 (tail z) (fun j => f (.later b j))

end Charts

namespace Setup

variable (s : Setup l)
abbrev Returned (q : Word l) := Charts.Returned q (s.charts q)

def land (q : Word l) (u : s.Returned q) : Space l := Charts.land q (s.charts q) u

theorem labels_land (q : Word l) (u : s.Returned q) :
    coordLabels (roots l) (s.land q u) = q := Charts.labels q _ u

theorem land_inj (x y : Sigma s.Returned) (e : s.land x.1 x.2 = s.land y.1 y.2) : x = y := by
  obtain ⟨q,u⟩ := x
  obtain ⟨p,v⟩ := y
  have h := congrArg (coordLabels (roots l)) e
  rw [labels_land,labels_land] at h
  change q = p at h
  subst p
  exact congrArg (Sigma.mk q) (Charts.land_inj q (s.charts q) u v e)

theorem decode_land (q : Word l) (u : s.Returned q) (w : PackedHistory.History s.batches)
    (valid : s.Valid q w) :
    s.decision (s.land q u) = some (PackedHistory.execute s.policy w) := by
  rw [decision,labels_land]
  exact recover_exact _ _ _ _ _ _ valid

end Setup
end ThinMatmul.ReaderPolicy
