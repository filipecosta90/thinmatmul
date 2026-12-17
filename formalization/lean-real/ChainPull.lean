import ThinMatmul.PackedBranchReturned

/-! Reindex the returned copies by a history, an intermediate
coordinate, and the pair of returned dots. -/
namespace ThinMatmul.ChainRows
open Lean.Grind MultiTensor
open MultiState (Coord schedule schedule_nd)
open PackedHistory (Batch History all all_nd)
open PackedRestriction (Dot Row)
open PackedDigit (cross cross_nodup)
open PackedBranch (unpack unpack_mem choose choose_eq)
open Panel (total total_congr)
noncomputable section
open Classical
universe u
variable {K : Type u} [CommRing K] {s I x y : Nat}

theorem unpack_inj (l : List Batch) (u v : List Row) (hu : u.Nodup) (hv : v.Nodup) :
    Function.Injective (unpack (I:=I) (a:=x) (b:=y) (s:=s) l u v) := by
  intro a b e
  obtain ⟨hist,rest⟩ := Prod.mk.inj e
  obtain ⟨coord,dot⟩ := Prod.mk.inj rest
  obtain ⟨i,coords⟩ := Prod.mk.inj coord
  obtain ⟨j,cs⟩ := Prod.mk.inj coords
  obtain ⟨k,r⟩ := Prod.mk.inj cs
  obtain ⟨d₁,d₂⟩ := Prod.mk.inj dot
  exact Prod.ext ((choose_eq _ (all_nd l) _ _).mp (Prod.ext i hist))
    (Prod.ext ((choose_eq u hu _ _).mp (Prod.ext j d₁))
      (Prod.ext ((choose_eq v hv _ _).mp (Prod.ext k d₂)) r))

theorem take_mem (l : List Batch) (u v : List Row) (f : Fin s → Nat)
    (c : Coord (I*(all l).length) (x*u.length) (y*v.length) s)
    (hc : c ∈ schedule _ _ _ f) : (unpack l u v c).2.1 ∈ schedule I x y f :=
  (member (member (unpack_mem l u v f c hc)).2).1

def pull (l : List Batch) (u v : List Row) (f : Fin s → Nat)
    (g : Coord (I*(all l).length) (x*u.length) (y*v.length) s → K)
    (h : History l) (z : Coord I x y s) (d : Dot) : K :=
  if e : ∃ c ∈ schedule _ _ _ f, unpack l u v c = (h,z,d) then g e.choose else 0

theorem total_lookup {S T : Type} (a : List S) (b : List T) (da : a.Nodup) (db : b.Nodup)
    (e : S → T) (inj : Function.Injective e) (mem : ∀ c ∈ a, e c ∈ b)
    (F : T → K) (g : S → K) :
    total a (fun c => F (e c) * g c) = total b (fun t =>
      F t * (if h : ∃ c ∈ a, e c = t then g h.choose else 0)) := by
  refine Eq.trans ?_ ((Panel.exchange a b (fun c t => delta (e c) t * (F t * g c))).trans ?_)
  · exact total_congr _ fun c hc => (pick b db (e c) (mem c hc) (fun t => F t * g c)).symm
  apply total_congr
  intro t _
  split
  · rename_i h
    refine Eq.trans ?_ (pick a da h.choose h.choose_spec.1 (fun c => F t * g c))
    apply total_congr
    intro c _
    have iff : e c = t ↔ h.choose = c :=
      ⟨fun r => inj (h.choose_spec.2.trans r.symm),fun r => r ▸ h.choose_spec.2⟩
    simp only [delta,iff]
  · rename_i h
    rw [Semiring.mul_zero]
    refine Eq.trans ?_ (Panel.total_zero a)
    apply total_congr
    intro c hc
    have ne : e c ≠ t := fun r => h ⟨c,hc,r⟩
    simp [delta,ne,Semiring.zero_mul]

theorem total_pull (I x y : Nat) (l : List Batch) (u v : List Row)
    (hu : u.Nodup) (hv : v.Nodup) (f : Fin s → Nat)
    (F : History l × Coord I x y s × Dot → K)
    (g : Coord (I*(all l).length) (x*u.length) (y*v.length) s → K) :
    total (schedule _ _ _ f) (fun c => F (unpack l u v c) * g c) =
    total (all l) (fun h => total (schedule I x y f) (fun z =>
      total (cross u v) (fun d => F (h,z,d) * pull l u v f g h z d))) := by
  refine (total_lookup (schedule _ _ _ f) (cross (all l) (cross (schedule I x y f) (cross u v)))
    (schedule_nd ..) (cross_nodup (all_nd l) (cross_nodup (schedule_nd ..) (cross_nodup hu hv)))
    (unpack l u v) (unpack_inj _ _ _ hu hv) (unpack_mem _ _ _ _) F g).trans ?_
  refine (pair_sum _ _ _).trans ?_
  exact total_congr _ fun _ _ => pair_sum _ _ _

end
end ThinMatmul.ChainRows
