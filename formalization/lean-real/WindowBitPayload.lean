import WindowReceipt
import WindowBits
import RamScoreRat

/-! The signed stream contains every coefficient coordinate including zeros
and repeated entries. Every rational grade contributes its numerator followed
by its positive denominator. Order and multiplicities follow the stored lists. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5400
namespace ThinMatmul.BudgetTransfer.Flat
open Layer IntegralAlgebra ShortListScale SmoothOrders
open Aspect.Scale (eraseSteps)
variable {I x y k n C d m P s M B : ℕ}

namespace Payload

def cells (code : Code m s P) : List ℤ :=
  code.flatMap fun table => table.entries.flatMap fun row =>
    (row.main :: row.extra).flatMap fun u => u.2.entries

def grades (tests : List (Mask s)) : List ℤ :=
  tests.flatMap fun b => b.grade.entries.flatMap fun q => [q.num,(q.den:ℤ)]

private theorem count {A T : Type} {l : List A} {f : A → List T} {a b : ℕ}
    (h : l.length ≤ a) (g : ∀ i ∈ l, (f i).length ≤ b) :
    (l.flatMap f).length ≤ a*b := by
  apply le_trans _ (Nat.mul_le_mul_right _ h)
  clear h
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (ih (fun j hj => g j (List.mem_cons_of_mem _ hj))) (g i List.mem_cons_self)

def cellLimit (M : ℕ) := M*(M*((M+1)*M))

theorem count_cells (l : Code m s P) (steps : l.length ≤ M) (slots : s ≤ M)
    (fan : P ≤ M) (dim : Fourier.rank (orders m) ≤ M) :
    (cells (m:=m) l).length ≤ cellLimit M := by
  refine count steps (fun tab _ => count (tab.len.le.trans slots) (fun row _ =>
    count (by rw [List.length_cons];exact Nat.succ_le_succ (row.fit.trans fan)) ?_))
  exact fun u _ => u.2.len.le.trans dim

theorem count_grades (tests : List (Mask s)) (slots : s ≤ M) (len : tests.length ≤ M) :
    (grades tests).length ≤ M*(M*2) :=
  count len (fun b _ => count (b.grade.len.le.trans slots) (fun _ _ => le_rfl))

theorem edge {S : Type} (e : S ≃ Fin s) (steps : List (Step (E m) S P))
    (h : ∀ f ∈ read (m:=m) (store (m:=m) e steps), EdgeBits m B f)
    (z : ℤ) (hz : z ∈ cells (m:=m) (store (m:=m) e steps)) : z.natAbs ≤ 2^B := by
  rw [read_store] at h
  obtain ⟨table,ht,hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ht
  obtain ⟨row,hr,hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
  obtain ⟨u,hu,hz⟩ := List.mem_flatMap.mp hz
  let r := changeSlots e f i
  have hh : ∀ a ∈ r.main :: r.extra, Height (orders m) a.2 (2^B) :=
    h _ (List.mem_map_of_mem hf) i
  change u ∈ (compress (m:=m) r).main :: (compress (m:=m) r).extra at hu
  let f' := fun v : Fin s × E m => (v.1,pack (m:=m) v.2)
  change u ∈ (r.main :: r.extra).map f' at hu
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hz
  exact hh v hv j

theorem rational (a : Data I x y k m) (h : a.Valid n d C) (size : a.s ≤ M) (lim : n^C ≤ M)
    (z : ℤ) (hz : z ∈ grades a.tests) : z.natAbs ≤ M*M+M := by
  obtain ⟨b,hb,hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨q,hq,hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hq
  let j : Fin a.s := ⟨i.val, i.isLt.trans_eq b.grade.len⟩
  have test : b.band ∈ a.bs := List.mem_map_of_mem hb
  have law := h.grades _ (List.mem_map_of_mem test)
  have hi := a.layout.slots.covers j
  have s' : a.layout.slots.entries.length ≤ M := by
    simpa only [Data.layout,Schedule.fin,List.length_finRange] using size
  have num := (RamScore.grade_num law j hi).trans (Nat.mul_le_mul lim s')
  have den := (GradeLaw.denominator law j hi).trans s'
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact num.trans (Nat.le_add_right _ _)
  · rw [Int.natAbs_natCast]
    exact den.trans (Nat.le_add_left _ _)

end Payload

def Data.payload (a : Data I x y k m) : List ℤ :=
  Payload.cells (m:=m) a.first ++ Payload.cells (m:=m) a.right ++
    Payload.cells (m:=m) a.output ++ Payload.grades a.tests

namespace View
open Payload
variable (w : View I x y k m)

theorem values_length (p : w.Small M) :
    w.extract.payload.length ≤ 3*cellLimit M + M*(M*2) := by
  have a := count_cells (m:=m) w.extract.first (M:=M) (by
    simpa only [extract,store,List.length_map,eraseSteps] using p.X) p.s p.P p.dim
  have b := count_cells (m:=m) w.extract.right (M:=M) (by
    simpa only [extract,store,List.length_map,eraseSteps] using p.Y) p.u p.Q p.dim
  have c := count_cells (m:=m) w.extract.output (M:=M) (by
    simpa only [extract,store,List.length_map,eraseSteps] using p.Z) p.v p.B p.dim
  have r := count_grades w.extract.tests p.s (by
    simpa only [extract,List.length_map] using p.tests)
  simp only [Data.payload,List.length_append];omega

theorem values_height (p : w.Small M) (h : w.extract.Valid n d C)
    (cap : bitCap n C ≤ M) (lim : n^C ≤ M) :
    ∀ z ∈ w.extract.payload, z.natAbs ≤ 2^(M*M+M) := by
  have co := Nat.pow_le_pow_right (by decide : 0 < 2) (cap.trans (Nat.le_add_left M (M*M)))
  intro z hz
  simp only [Data.payload,List.mem_append] at hz
  rcases hz with ((hz|hz)|hz)|hz
  · exact (edge (m:=m) w.f (eraseSteps w.X) h.X z hz).trans co
  · exact (edge (m:=m) w.g (eraseSteps w.Y) h.Y z hz).trans co
  · exact (edge (m:=m) w.h (eraseSteps w.Z) h.Z z hz).trans co
  · exact (rational w.extract h p.s lim z hz).trans Nat.lt_two_pow_self.le

end View
end ThinMatmul.BudgetTransfer.Flat
