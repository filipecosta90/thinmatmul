import RamProbeFrame

/-! Materialize one archive bottom-up. All calls from the next layer
access the tables of the preceding layer, so no preceding stage is
expanded again. The counter includes all output probes of replicated
programs, even those issued during gate relocation. -/
namespace ThinMatmul.WordRAM.Flat
open Straight
variable {I x y k r e u v a b c N M d m : ℕ}

def snapshot (p : Named a b c) (z : View p.P m) : Named a b c × ℕ :=
  letI := p.eq
  let w := z.install
  (⟨w.1,p.eq⟩,w.2)

theorem snapshot_spec (p : Named a b c) (z : View p.P m) :
    (snapshot p z).1 = p ∧ (snapshot p z).2 ≤ m*(2*p.P.work+a*c) := by
  let _ := p.eq
  exact ⟨same z.install_ok.1,z.install_ok.2⟩

def viewStep (p : Named a b c) (L : Frame I x y k r e u v)
    (hi : 0<I) (hx : 0<x) (hk : 0<k) (hu : 0<u) (hv : 0<v)
    (rows : N≤a*x*u) (inner : M≤b*y*v) :
    View (applyFrame p L hi hx hk hu hv rows inner).P 13 := by
  letI := p.eq
  unfold applyFrame
  split
  · rename_i hp
    exact L.view p.P hp hi hx hk hu hv rows inner
  · exact ⟨(Probe.leaf _).relax (by decide),(Probe.leaf _).relax (by decide),
      (Probe.leaf _).relax (by decide)⟩

namespace Archive

def visit {a b c d : ℕ} : Archive a b c d → Named a b c × ℕ
  | .start _ _ =>
    let p := replay (.start a b)
    snapshot p (View.base p.P)
  | .step prev L hi hx hk hu hv rows inner =>
    let p := visit prev
    let t := applyFrame p.1 L hi hx hk hu hv rows inner
    let z := snapshot t (viewStep p.1 L hi hx hk hu hv rows inner)
    (z.1,p.2+z.2)

theorem visit_eq (v : Archive a b c d) : v.visit.1 = replay v := by
  induction v with
  | start => exact (snapshot_spec ..).1
  | step prev L hi hx hk hu hv rows inner ih =>
    simp only [visit,ih,(snapshot_spec ..).1]
    rfl

theorem header (v : Archive a b c d) :
    a ≤ v.size ∧ b ≤ v.size ∧ c ≤ (v.size+1)^d := by
  induction v with
  | start => simp only [size,pow_zero]; omega
  | @step a b c d N M I x y k r e u v prev L hi hx hk hu hv rows inner ih =>
    rw [size,pow_succ]
    exact ⟨by omega,by omega,
      Nat.mul_le_mul (ih.2.2.trans (Nat.pow_le_pow_left (by omega) _))
        (by unfold Frame.size;omega)⟩

theorem area_bound (v : Archive a b c d) :
    a*c ≤ envelope d v.size := by
  have h := v.header
  have z := Nat.mul_le_mul (h.1.trans (Nat.le_succ _)) h.2.2
  rw [← pow_succ'] at z
  apply (z.trans (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega : d+1 ≤ 4*d+2))).trans
  exact (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by unfold growth;decide))).trans
    (Nat.le_mul_of_pos_right _ (by decide))

def requests (d n : ℕ) := 39 * envelope d n

theorem allowance (s : Script a b c d) {p : Named a b c}
    (h : p = replay (extract s)) {z : View p.P m} (size : m ≤ 13) :
    (snapshot p z).2 ≤ requests d (extract s).size := by
  have w : p.P.work ≤ envelope d (extract s).size := by
    rw [h,replay_exact]
    exact expanded s
  apply (snapshot_spec p z).2.trans
  apply (Nat.mul_le_mul size (Nat.add_le_add (Nat.mul_le_mul_left _ w)
    (area_bound (extract s)))).trans
  unfold requests
  omega

theorem visit_bound (s : Script a b c d) :
    (extract s).visit.2 ≤ (d+1)*requests d (extract s).size := by
  induction s with
  | vector a b =>
    rw [show (0:ℕ)+1=1 by rfl,one_mul]
    exact allowance (.vector a b) rfl (by decide)
  | @stage a b c d N M I x y k r e u v prev F B ok left right out hi hx hk hu hv rows inner ha hb hc ih =>
    let s := Script.stage prev F B ok left right out hi hx hk hu hv rows inner ha hb hc
    have h : (extract prev).size ≤ (extract s).size := by
      rw [show s = _ from rfl,extract,size];omega
    have mono := Nat.mul_le_mul_left 39 (envelope_next d h)
    rw [extract,visit,Nat.succ_mul]
    apply Nat.add_le_add (ih.trans (Nat.mul_le_mul_left _ mono))
    apply allowance s _ (by decide)
    rw [visit_eq]
    rfl

/-- The allowance for every replication site can be instantiated by
the measured total across *all* sites, including nested sites. -/
theorem paid (s : Script a b c d) :
    let v := extract s
    let q := (d+1)*requests d v.size
    v.visit.1 = named s.emit ∧ v.visit.2 ≤ q ∧
    copies q v ≤ d*allotment q d v.size :=
  ⟨(visit_eq _).trans (replay_exact s),visit_bound s,copies_bound _ s⟩

end Archive
end ThinMatmul.WordRAM.Flat

namespace ThinMatmul.WordRAM.Flat.Data
open Straight
variable {a b c : ℕ}

def cachedLast (v : Data a b c) : Named a c b :=
  let p := v.records.visit.1
  ⟨p.P.cropCode le_rfl le_rfl v.room,p.eq⟩

def cachedInner (v : Data a b c) : Named a b c :=
  let p := v.cachedLast
  letI := p.eq
  ⟨p.P.reorient,p.eq⟩

theorem cachedLast_eq (v : Data a b c) : v.cachedLast = v.last := by
  unfold cachedLast last
  rw [Archive.visit_eq]

theorem cachedInner_eq (v : Data a b c) : v.cachedInner = v.middle := by
  unfold cachedInner middle
  rw [cachedLast_eq]

end ThinMatmul.WordRAM.Flat.Data
