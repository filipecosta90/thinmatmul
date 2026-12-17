import RamProbeBank

/-! The structural probes for each component of the narrow panel,
and the measured whole-archive passes. The price here counts calls
to elementary routing functions, without assigning a bit cost to
those functions. -/
namespace ThinMatmul.WordRAM.Flat
open Straight Panel
open Straight.Add

namespace Bank
variable {Q s t : ℕ} (B : Batch Q s t) (g : B.Ready)

def firstWork (g : B.Ready) :=
  (forward B.alpha B.nd B.sep.1 (long B).length g.large
    (by rw [long,indices_size,g.full];exact g.dims.1)).2

def secondWork (g : B.Ready) :=
  (forward B.alpha B.nd (ready_d g).1 (Straight.store B).length g.large (ready_d g).2).2

def reverseWork (g : B.Ready) :=
  (flipped B.alpha B.nd (ready_d g).1 (Straight.store B).length g.large (ready_d g).2).visits

def bound (w : ℕ) := 40000*(2*w)*(2000000000*(2*w)+2*w^2)

theorem limited {k m w : ℕ} (fit : k*m ≤ 2*w) (km : m ≤ w) :
    40000*k*m*(2000000000*k*m+k*m^2) ≤ bound w := by
  have h : k*m^2 ≤ 2*w^2 := by
    rw [sq,sq,←mul_assoc,←mul_assoc 2]
    exact Nat.mul_le_mul fit km
  rw [bound,mul_assoc 40000,mul_assoc 2000000000]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ fit)
    (Nat.add_le_add (Nat.mul_le_mul_left _ fit) h)

include g in
theorem bank_bounds {w : ℕ} (room : Q*s*s ≤ w) :
    firstWork B g ≤ bound w ∧ secondWork B g ≤ bound w ∧
    reverseWork B g ≤ 8*(2000000002*(2*w)+1)^2 := by
  let l := (long B).length
  have len : l = s*s := by unfold l long;rw [indices_size,g.full]
  have longer : B.t ≤ l := len.symm ▸ g.dims.1
  have qle : Q ≤ w := ((Nat.le_mul_of_pos_right Q B.ps).trans
    (Nat.le_mul_of_pos_right _ B.ps)).trans room
  have sle : s*s ≤ w := (Nat.le_mul_of_pos_left _ B.pq).trans
    (by rw [mul_assoc Q] at room;exact room)
  have fst : l*B.alpha.size^B.t ≤ 2*w := by
    rw [len,←B.many,mul_comm,←mul_assoc Q]
    omega
  have snd : (Straight.store B).length*B.alpha.size^B.d ≤ 2*w := by
    rw [g.full]
    apply le_trans (Nat.mul_le_mul_right _ g.storage_length.2)
    rw [mul_assoc 2,←mul_assoc Q]
    exact Nat.mul_le_mul_left _ room
  obtain ⟨hd,hm⟩ := ready_d g
  exact ⟨(forward_ok B.alpha B.nd B.sep.1 l g.large longer).2.trans
      (limited fst (B.many.symm.le.trans qle)),
    (forward_ok B.alpha B.nd hd _ g.large hm).2.trans (limited snd (g.full.le.trans sle)),
    (flip_ok B.alpha B.nd hd _ g.large hm).2.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.succ_le_succ ((mul_assoc _ _ _).le.trans (Nat.mul_le_mul_left _ snd))) _))⟩
end Bank

namespace Archive
variable {a b c d : ℕ}
set_option exponentiation.threshold 262144

def probes {a b c d : ℕ} : Archive a b c d → ℕ
  | .start .. => 0
  | .step prev _ _ _ _ hu hv _ _ => prev.probes + (panelVisits hu hv).2

def maxPanel (n : ℕ) := ceiling n n * (200000000001*n*n)

theorem panel_bound (v : Archive a b c d) (n : ℕ) (h : v.size ≤ n) :
    v.probes ≤ d*maxPanel n := by
  induction v with
  | start => simp [probes]
  | @step a b c d N M I x y k r e u v prev L hi hx hk hu hv rows inner ih =>
    rw [size,Frame.size] at h
    rw [probes,Nat.succ_mul]
    refine Nat.add_le_add (ih (by omega)) ((panelVisits_spec hu hv).2.trans ?_)
    have x' : u ≤ n := by omega
    have y' : v ≤ n := by omega
    unfold maxPanel ceiling
    gcongr

def allowanceFor (d n : ℕ) := (d+1)*requests d n
def measured (v : Archive a b c d) :=
  v.setup+v.visit.2+copies (allowanceFor d v.size) v+v.probes
def limit (d n : ℕ) :=
  budget d n+allowanceFor d n+d*allotment (allowanceFor d n) d n+d*maxPanel n

theorem measured_bound (s : Script a b c d) :
    (extract s).measured ≤ limit d (extract s).size :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (setup_bound s) (visit_bound s))
    (copies_bound _ s)) (panel_bound _ _ le_rfl)
end Archive
end ThinMatmul.WordRAM.Flat

namespace ThinMatmul.WordRAM.Provision
variable {q : Request} {result : Backend → Prop}

theorem measured_middle (h : Provision q false result) :
    ∃ v : Flat.Data q.a q.b q.c, v.Ready ∧
      v.records.measured ≤ Flat.Archive.limit 3 v.records.size ∧
      result v.cachedInner.provide := by
  obtain ⟨u,ok,_⟩ := h.possible
  obtain ⟨good,limit⟩ := u.middle.available ok
  refine ⟨Flat.store u,Flat.Data.ready u,Flat.Archive.measured_bound u.script,h.run _ ?_⟩
  rw [Flat.Data.cachedInner_eq,Flat.Data.middle_store]
  exact ⟨_,Named.provide_ok _ _,good,limit⟩

theorem measured_last (h : Provision q true result) :
    ∃ v : Flat.Data q.a q.b q.c, v.Ready ∧
      v.records.measured ≤ Flat.Archive.limit 3 v.records.size ∧
      result v.cachedLast.provide := by
  obtain ⟨u,_,ok⟩ := h.possible
  obtain ⟨good,limit⟩ := u.last.available ok
  refine ⟨Flat.store u,Flat.Data.ready u,Flat.Archive.measured_bound u.script,h.run _ ?_⟩
  rw [Flat.Data.cachedLast_eq,Flat.Data.last_store]
  exact ⟨_,Named.provide_ok _ _,good,limit⟩

end ThinMatmul.WordRAM.Provision
