import RefreshCoarse
import RefreshPair

/-! Record the output at the end of each coarse slot, counting the
initial slot after its mandatory refresh. A refreshed slot may have
arbitrary internal marks. A silent one retains exactly its input. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace ThinMatmul.Border.Refresh
open Real
variable {s : List (Fin 3)} {l : List ℕ} {k : ℕ}
variable {o i : Fin 3} {w : Path} {ts : List ℝ}

def visits (i : Fin 3) : Fin 3 → List Flag → ℕ
  | _, [] => 0
  | o, f::u => (if f.getD o=i then 1 else 0) + visits i (f.getD o) u

theorem visits_idle (i o : Fin 3) (u : List Flag) (n : ℕ) :
    visits i o (List.replicate n none ++ u) = (if o=i then n else 0)+visits i o u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,visits]
    simp only [Option.getD_none,ih]
    split <;> omega

theorem visits_encode (o i : Fin 3) (len : l.length=s.length)
    (pos : ∀ a∈l, 0<a) : visits i o (encode s l) = field i s l := by
  induction s generalizing l o with
  | nil => simp at len;subst l;rfl
  | cons j s ih =>
    cases l with
    | nil => simp at len
    | cons a l =>
      have p := pos a List.mem_cons_self
      rw [encode,visits,visits_idle,field]
      simp only [Option.getD_some,ih j (Nat.succ.inj len)
        (fun _ h => pos _ (List.mem_cons_of_mem _ h))]
      split <;> omega

theorem occupation_cap (i o : Fin 3) (ht : Ready ts) (w : Path) :
    0≤occupation i ts o w ∧ occupation i ts o w≤spanTime ts := by
  induction ts generalizing o w with
  | nil => simp [spanTime]
  | cons t ts ih =>
    cases w with
    | nil => exact ⟨le_rfl,time_nonneg ht⟩
    | cons h w =>
      obtain ⟨j,b⟩ := h
      have step := ht.head
      have p := neg_nonneg.mpr (log_nonpos (by linarith : 0≤1-t) (by linarith))
      have tail := ih (if b then j else o) ht.tail w
      rw [occupation_cons]
      have eq : spanTime (t::ts) = -log (1-t)+spanTime ts := rfl
      rw [eq]
      split <;> constructor <;> linarith [tail.1,tail.2]

theorem occupation_silent (i o : Fin 3) (hw : w.length=ts.length)
    (silent : lastFlag w=none) :
    occupation i ts o w = if o=i then spanTime ts else 0 := by
  induction ts generalizing w with
  | nil => simp [spanTime]
  | cons t ts ih =>
    cases w with
    | nil => simp at hw
    | cons h w =>
      obtain ⟨j,b⟩ := h
      rw [lastFlag] at silent
      cases e : lastFlag w with
      | some v => simp [e] at silent
      | none =>
        cases b with
        | true => simp [e] at silent
        | false =>
          rw [occupation_cons]
          simp only [Bool.false_eq_true,ite_false,ih (Nat.succ.inj hw) e]
          rw [show spanTime (t::ts) = -log (1-t)+spanTime ts by rfl]
          split <;> simp

def changed : Flag → ℕ
  | none => 0
  | some _ => 1

theorem occupation_slot (hk : 2≤k) (i o : Fin 3) (ht : Ready ts)
    (c : cell k ts) (hw : w.length=ts.length) :
    |occupation i ts o w - ((if (lastFlag w).getD o=i then 1 else 0:ℕ):ℝ)*unitTime k|
      ≤ (unitTime k)^2 + 2*unitTime k*(changed (lastFlag w)) := by
  have p : 0<unitTime k := (cutRate hk).1
  have q : unitTime k ≤ 1/2 := (cutRate hk).2
  have m := occupation_cap i o ht w
  cases e : lastFlag w with
  | none =>
    rw [occupation_silent i o hw e,changed,Option.getD_none]
    by_cases a : o=i
    · simp [a,abs_of_nonneg (sub_nonneg.mpr c.1)]
      linarith [c.2]
    simp [a,sq_nonneg]
  | some j =>
    have up : spanTime ts ≤ 2*unitTime k := by nlinarith [c.2]
    rw [abs_le,changed,Option.getD_some]
    split <;> push_cast <;> constructor <;> linarith [m.1,m.2,sq_nonneg (unitTime k)]

end ThinMatmul.Border.Refresh
