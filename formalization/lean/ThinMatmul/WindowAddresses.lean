import ThinMatmul.WindowCacheCost
import ThinMatmul.WindowScheduledProof

/-!
# Distinct input and output ports

The padded reader schedules enumerate every slot exactly once.
The scans can therefore use the original schedules for both ports
without changing the distribution used by the moment calculation.
-/
namespace ThinMatmul.Window.Parts
variable {X : Type} {I : X → Type} {P : Nat} (p : Parts I P)

theorem distinct (s : Schedule X) (hs : s.entries.Nodup)
    (hr : ∀ x, (p.rows x).entries.Nodup) : (p.schedule s).entries.Nodup := by
  change (p.slots s.entries).Nodup
  generalize s.entries = l at *
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp hs
    change (((p.rows a).entries.map (Sigma.mk a)) ++ p.slots l).Nodup
    refine List.nodup_append.mpr ⟨?_,ih hl,?_⟩
    · apply List.Pairwise.map _ _ (hr a)
      intro i j ne eq
      cases eq
      exact ne rfl
    · intro i hi j hj eq
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hi
      subst j
      exact ha ((p.mem l _).mp hj)

end ThinMatmul.Window.Parts

namespace ThinMatmul.BlockVariance.Reader
open Lean.Grind WindowShear
universe u
variable {K : Type u} [CommRing K] {N : Nat}

theorem root_distinct (a : Reader K N) : a.root.schedule.entries.Nodup :=
  (ReaderResidue.parts a.shape).distinct a.D.schedule a.D.schedule_nd
    (fun x => (a.shape x).schedule_nd)

theorem slots_distinct (h : Nat) (l : List (Reader K N)) :
    (slots h (roots l)).entries.Nodup := by
  induction l with
  | nil => change [()].Nodup; simp
  | cons a l ih =>
    exact Dense.distinct_pair ((Schedule.fin h).pair a.root.schedule) (slots h (roots l))
      (Dense.distinct_pair _ _ (List.nodup_finRange h) a.root_distinct) ih

def cellEq (h : Nat) : (l : List (Reader K N)) → DecidableEq (Cells h (roots l))
  | [] => inferInstanceAs (DecidableEq Unit)
  | a::l =>
    letI : DecidableEq (Local a) := a.eq
    letI := cellEq h l
    inferInstanceAs (DecidableEq ((Fin h × Local a) × Cells h (roots l)))

end ThinMatmul.BlockVariance.Reader
