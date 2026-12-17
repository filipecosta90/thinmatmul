import ClockBill
import LiveSelect
import LiveChronology

/-! Recover the exact mesh group of a routed block from either endpoint.
Disjointness of the mesh makes the containing group unique. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 5500
namespace ThinMatmul.LiveCap.Computed
open Population (ell r)
open SingleRun (Trace mesh)
open PackedBranch (Job Shapes Dots Pools Plan Group Pooled)
open PackedFourier (Ticket Chain)
open BlockVariance (parts)
open Adaptive (cfg)
open ChainRows (Occurs)
variable {n d s L m : ℕ} {hn : 513 ≤ n} {z : Adaptive} {plain : Bool}
  {jobs : List Job} {F G U W : Shapes s} {x : Pools} {V : Dots}
  {bs before after : List (List Job)}
  {g : Group s (n^50) bs (PackedFourier.loan s n) U W}
  {q : Plan s jobs F G} {ok : Pooled jobs (n^50) V x}

theorem Stamped.visit {ts : List Ticket} {E E' : Shapes m} {p : Chain m n ts E E'}
    (a : Stamped z p) (seen : Occurs g p) (hn : 257 ≤ n) :
    ∃ l ∈ mesh n, ZeroTilt.Aligned (logTrace hn z s) l ⟨s,bs⟩ ∧ Tested (cfg n z) (blocks n l) g := by
  induction seen with
  | head => exact a.1 hn
  | next _ _ _ _ _ ih => exact ih a.2

private theorem unique_band {ls : List (List ℕ)} {w v : List ℕ} {j : ℕ}
    (nd : ls.flatten.Nodup) (hw : w ∈ ls) (hv : v ∈ ls) (jw : j ∈ w) (jv : j ∈ v) :
    w = v := by
  induction ls with
  | nil => contradiction
  | cons a l ih =>
    rw [List.flatten_cons,List.nodup_append] at nd
    rcases List.mem_cons.mp hw with h|hw
    · subst w
      rcases List.mem_cons.mp hv with e|hv
      · exact e.symm
      · exact False.elim (nd.2.2 j jw j (List.mem_flatten.mpr ⟨v,hv,jv⟩) rfl)
    · rcases List.mem_cons.mp hv with e|hv
      · subst v
        exact False.elim (nd.2.2 j jv j (List.mem_flatten.mpr ⟨w,hw,jw⟩) rfl)
      · exact ih nd.2.1 hw hv

def lookup (n j : ℕ) := ((mesh n).find? fun a => a.contains j).getD []

private theorem lookup_eq {w : List ℕ} {j : ℕ} (hn : 513 ≤ n) (hw : w ∈ mesh n)
    (hj : j ∈ w) : lookup n j = w := by
  have nd : (mesh n).flatten.Nodup := by
    rw [mesh,BlockVariance.groups_flat (Nat.mul_pos (Population.mesh_size (show 257 ≤ n by omega)).1
      (Population.ell_pos n))]
    exact List.nodup_range
  unfold lookup
  cases e : (mesh n).find? (fun a => a.contains j) with
  | none => exact False.elim ((List.find?_eq_none.mp e w hw) (List.contains_iff_mem.mpr hj))
  | some a =>
    have h : a.contains j = true := List.find?_some (p:=fun a : List ℕ => a.contains j) e
    exact unique_band nd (List.mem_of_find?_eq_some e) hw (List.contains_iff_mem.mp h) hj

def siteAt (b : BudgetTransfer.Packed L (Adaptive.traces hn d z) plain)
    (stamp : Stamped z b.path.built.path) (seen : Occurs g b.path.built.path)
    (atq : AtBlock q ok g before after) :
    {u : Site n d s jobs V // Marked (cfg n z) u.chunk q} := by
  have hs := (actual b seen).1
  have narrow := (actual b seen).2.1
  let l := Inventory.interval hs F G
  let chunk := lookup n (l.headD 0)
  let T := logTrace (show 257 ≤ n by omega) z s
  have valid : chunk ∈ mesh n ∧ ZeroTilt.Aligned T chunk ⟨s,before ++ jobs :: after⟩ ∧
      Marked (cfg n z) (piece n chunk before.length) q := by
    obtain ⟨w,hw,align,test⟩ := stamp.visit seen (show 257 ≤ n by omega)
    rw [atq.cut.1] at align
    let u : Site n d s jobs V :=
      ⟨z.M n,z.hm n,T,w,before,after,hn,hs,narrow,b.path.built.hu,hw,align,atq.cut.2⟩
    have mark : Marked (cfg n z) u.chunk q := test atq
    have eq : l = u.chunk := Inventory.interval_eq u mark
    have pos := LiveChart.part_pos (Nat.pow_pos (Population.ell_pos n)) _ _ u.short.1
    have mem : u.chunk.headD 0 ∈ u.chunk := by
      cases h : u.chunk with
      | nil => simp [h] at pos
      | cons => exact List.mem_cons_self
    have hit : u.chunk.headD 0 ∈ w := by
      rw [← BlockVariance.parts_flat (w:=ell n^2) (Nat.pow_pos (Population.ell_pos n)) w]
      exact List.mem_flatten.mpr ⟨_,u.short.1,mem⟩
    have same : chunk = w := by unfold chunk; rw [eq]; exact lookup_eq hn hw hit
    rw [same]
    exact ⟨hw,align,mark⟩
  exact ⟨⟨z.M n,z.hm n,T,chunk,before,after,hn,hs,narrow,b.path.built.hu,
    valid.1,valid.2.1,atq.cut.2⟩,valid.2.2⟩

end ThinMatmul.LiveCap.Computed
