import MeshEncode
import MeshCheck
import MeshSupply
import MeshInvoice

/-! Bounded deterministic search. Use direct multiplication as the
initial offer. Larger cost targets are then met without searching for
a witness above the direct work, which supplies an integer cutoff. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5300
set_option cleanup.letToHave false
namespace ThinMatmul.Aspect.Mesh
open Scale
open Splits.Mesh (Guard makeSize emit)
open ShortListScale (Φ)
open Population (r ell)
open SingleRun (loan)
open ThinMatmul.Shape (gain)
variable {a b c n d i j k M B : ℕ} {s : Size}
open Splits.Mesh (accept accept_iff)
attribute [local csimp] Engine.amount_eq Engine.stretch_eq

abbrev Tariff := Meter 150001 (@Issued)

def cutoff (a b c : ℕ) := 2*(a*c*b)

def menu (a b c : ℕ) : List (Recipe a b c) :=
  let M := cutoff a b c
  (records (window M)).filterMap (read M a b c)

theorem menu_sound {p : Recipe a b c} (h : p ∈ menu a b c) :
    Short (cutoff a b c) p := by
  obtain ⟨_,_,eq⟩ := List.mem_filterMap.mp h
  exact read_some eq

theorem menu_complete {p : Recipe a b c} (h : Short (cutoff a b c) p) :
    p ∈ menu a b c := by
  obtain ⟨l,e,len,sm⟩ := encodable p h.2
  exact List.mem_filterMap.mpr ⟨l,records_exact.mpr ⟨len.trans_le h.1,sm⟩,read_of e h⟩

def pick (l : List (Recipe a b c)) : Built a b c :=
  l.foldr (fun p u =>
    let v := p.run
    if v.P.work < u.P.work then v else u) (Built.direct a b c)

theorem pick_bound (l : List (Recipe a b c)) :
    (pick l).P.work ≤ cutoff a b c ∧
      ∀ p ∈ l, (pick l).P.work ≤ p.run.P.work := by
  induction l with
  | nil => exact ⟨(Built.direct_cost ..).le,by simp⟩
  | cons p l ih =>
    have e : (pick (p::l)).P.work ≤ p.run.P.work ∧ (pick (p::l)).P.work ≤ (pick l).P.work := by
      change (if p.run.P.work < (pick l).P.work then p.run else pick l).P.work ≤ _ ∧
        (if p.run.P.work < (pick l).P.work then p.run else pick l).P.work ≤ _
      split <;> omega
    refine ⟨e.2.trans ih.1,?_⟩
    rw [List.forall_mem_cons]
    exact ⟨e.1,fun q h => e.2.trans (ih.2 q h)⟩

def build (a b c : ℕ) : Built a b c := pick (menu a b c)

theorem selects (p : Recipe a b c) {x : ℝ} (small : Under x p.args)
    (len : p.length ≤ 11) (work : (p.run.P.work:ℝ) ≤ 2^x) :
    ((build a b c).P.work:ℝ) ≤ 2^x := by
  have e := pick_bound (menu a b c)
  rcases le_total (↑(cutoff a b c):ℝ) ((2:ℝ)^x) with h|h
  · exact le_trans (Nat.cast_le.mpr e.1) h
  have good : Short (cutoff a b c) p :=
    ⟨len,fun j hj => Nat.cast_le (α:=ℝ) |>.mp ((small _ hj).trans h)⟩
  exact le_trans (Nat.cast_le.mpr (e.2 p (menu_complete good))) work

theorem generated (T : Tariff) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (s : Size) (a b c : ℝ), [a,b,c].Perm [s.a,s.b,s.c] →
      ((build (side a) (side b) (side c)).P.work:ℝ) ≤ 2^(s.x+D*(1+s.err)) := by
  obtain ⟨_,_,h⟩ := supply
  obtain ⟨D,d,f⟩ := invoice T (by decide) (by norm_num) h
  refine ⟨D,d,?_⟩
  intro s a b c p
  obtain ⟨v,k,e,l⟩ := f s a b c p
  exact selects v e l k.work

end ThinMatmul.Aspect.Mesh
