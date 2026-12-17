import RouteTurn
namespace ThinMatmul.PackedBranch.Parallel
open Lean.Grind ThinMatmul.MultiTensor ThinMatmul.MultiState
open PackedHistory (Batch Rank Active)
open PackedRestriction (Siblings Node)
open ScanCircuit (sumOn)
universe u
variable {K : Type u} [CommRing K] {X Y Z R : Type} {s t l I Q U V W v a b c r n : Nat}
  {T D A B : Tensor K} {w : Batch} {e : Bool}
noncomputable section
open scoped Classical

namespace Test
variable {G J : Config s} {d d' : Rank w → Config s} {q : Rank w} {z : K}

def turned (sw : Bool) (x : Raw s) := if sw then reverse x else x

variable {i j : Raw s} {g : View K G d}

theorem held (sw : Bool) (h : w.held = 0) (p : AtX g q i j z) :
    AtX (turn sw g) q (turned sw i) (turned sw j) z := by
  cases sw
  · exact face_left h p
  · exact face_left h (mirror_left p)

theorem reads (sw : Bool) (h : w.held = if sw then 1 else 2) (p : AtY g q i j z) :
    AtX (turn sw g) q (turned sw i) (turned sw j) z := by
  cases sw
  · exact face_right h p
  · exact face_out h (mirror_right p)

theorem writes (sw : Bool) (h : w.held = if sw then 2 else 1) (p : AtZ g q i j z) :
    AtX (turn sw g) q (turned sw i) (turned sw j) z := by
  cases sw
  · exact face_out h p
  · exact face_right h (mirror_out p)

variable {J : Job} {L : Dots} (f : Frame K J L) (I : Nat) (α : Layout s J)
  (h : Rank J.batch)

def plane := sheet f.method.split f.method.pos α.active f.widths I
      (dotU J.batch J.sw f.entry) (dotW J.batch J.sw f.entry)
      (Nat.le_of_eq f.entry_eq.symm) α.split α.rest

def AtRow (i j : Raw s) (z : K) := AtX (focus f I α) h i j z

theorem active (p : AtX (focus f I α) h i j z)
    (x : (config I L α.start).X) (y : (config I (f.leave α h) (α.next h)).X)
    (src : ∀ t : (config I f.entry α.start).X, raw t = i → f.openAt.wire 2 1 id t = x)
    (dst : raw y = j) :
    x ∈ Flow.rows I L α.start ∧ y ∈ Flow.rows I (f.leave α h) (α.next h) ∧
      entry f I α h y x = z := by
  obtain ⟨a,ha,b,hb,ia,ib,k⟩ := p
  have ea := src a ia
  have eb : b = y := raw_inj (ib.trans dst.symm)
  subst x y
  refine ⟨f.openAt.wire_mem 2 1 (π:=id) (G:=α.start) rfl Shape.x ha,hb,?_⟩
  exact (hit (inj (I:=I) (s:=s) f.openAt 2 1 (π:=id) (by simp [Interpolate.Reorders])) ha ((focus f I α h).left b)).trans k

theorem active_left (side : J.batch.held = 0) (p : AtX (plane f I α) h i j z) :
    AtRow f I α h (turned J.sw i) (turned J.sw j) z :=
  focus_at f I α h _ _ (held J.sw side p)

theorem active_right (side : J.batch.held = if J.sw then 1 else 2)
    (p : AtY (plane f I α) h i j z) :
    AtRow f I α h (turned J.sw i) (turned J.sw j) z :=
  focus_at f I α h _ _ (reads J.sw side p)

theorem active_out (side : J.batch.held = if J.sw then 2 else 1)
    (p : AtZ (plane f I α) h i j z) :
    AtRow f I α h (turned J.sw i) (turned J.sw j) z :=
  focus_at f I α h _ _ (writes J.sw side p)

end Test
end
end ThinMatmul.PackedBranch.Parallel
