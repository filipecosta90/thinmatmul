import GroupRefreshSlots

/-! Deterministic comparison of the occupation clock with counts
on an arbitrary list of coarse cells and a final leftover piece. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ThinMatmul.Border.Refresh
open Real
variable {B : List (List ℝ)} {L : List ℝ} {k : ℕ} {w : Path}

theorem changed_cons (f : Flag) (u : List Flag) :
    ((f::u).filterMap id).length = changed f + (u.filterMap id).length := by
  cases f <;> simp [changed,Nat.add_comm]

theorem occupation_coarse (hk : 2≤k) (i o : Fin 3) (ht : Ready (B.flatten++L))
    (cells : ∀ t∈B, cell k t) (hw : w.length=(B.flatten++L).length) :
    |occupation i (B.flatten++L) o w - (visits i o (skim B w):ℝ)*unitTime k| ≤
      B.length*(unitTime k)^2+2*unitTime k*((skim B w).filterMap id).length+spanTime L := by
  induction B generalizing w o with
  | nil =>
    simp only [List.flatten_nil,List.nil_append] at ht ⊢
    obtain ⟨a,b⟩ := occupation_cap i o ht w
    simpa [skim,visits,abs_of_nonneg a] using b
  | cons t B ih =>
    rw [List.flatten_cons,List.append_assoc] at ht hw ⊢
    have h : t.length≤w.length := by rw [hw,List.length_append];omega
    have a : (w.take t.length).length=t.length := by simp [h]
    have b : (w.drop t.length).length=(B.flatten++L).length := by
      rw [List.length_drop,hw,List.length_append]
      omega
    have x := occupation_slot hk i o (ready_left ht) (cells _ List.mem_cons_self) a
    have y := ih ((lastFlag (w.take t.length)).getD o) (ready_right ht)
      (fun _ m => cells _ (List.mem_cons_of_mem _ m)) b
    have eq := tally_append (fun u _ s _ => if u=i then -log (1-s) else 0)
      o a (B.flatten++L) (w.drop t.length)
    rw [List.take_append_drop,last_flag] at eq
    change occupation i (t++(B.flatten++L)) o w = occupation i t o (w.take t.length)+
      occupation i (B.flatten++L) ((lastFlag (w.take t.length)).getD o) (w.drop t.length) at eq
    rw [eq,skim,visits,changed_cons,List.length_cons]
    push_cast at x ⊢
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp x).1,(abs_le.mp x).2,
      (abs_le.mp y).1,(abs_le.mp y).2]

theorem span_coarse (cells : ∀ t∈B, cell k t) :
    B.length*unitTime k ≤ spanTime B.flatten ∧
    spanTime B.flatten ≤ B.length*(unitTime k+(unitTime k)^2) := by
  induction B with
  | nil => simp [spanTime]
  | cons t B ih =>
    have a := cells _ List.mem_cons_self
    have b := ih (fun _ m => cells _ (List.mem_cons_of_mem _ m))
    rw [List.length_cons,List.flatten_cons,time_add]
    push_cast
    constructor <;> linarith only [a.1,a.2,b.1,b.2]

theorem clock_cost {m : ℕ} (hk : 2≤k) (cap : 16*m≤k) (len : B.length=k*m) :
    B.length*unitTime k=(m:ℝ) ∧
    B.length*(unitTime k)^2≤1 ∧ 2*unitTime k*m≤1 := by
  have kp : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have p : 2*(m:ℝ)≤k := by exact_mod_cast (show 2*m≤k by omega)
  have eq : B.length*unitTime k=(m:ℝ) := by rw [len,Nat.cast_mul,unitTime];field_simp
  refine ⟨eq,?_,?_⟩
  · rw [sq,← mul_assoc,eq,unitTime]
    field_simp
    linarith [Nat.cast_nonneg (α:=ℝ) m]
  rw [unitTime]
  field_simp
  linarith

end ThinMatmul.Border.Refresh
