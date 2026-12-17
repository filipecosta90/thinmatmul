import GroupRefreshScale
import RefreshDuration

/-! Greedy partition of the prescribed nonuniform dyadic clock into
nearly equal time cells. The final partial piece is kept explicitly. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace ThinMatmul.Border.Refresh
open Real
variable {ts : List ℝ} {a b : ℝ} {r N k n m ℓ : ℕ}

theorem span_cell (ha : 0<a) (small : ∀ t ∈ ts, -log (1-t) ≤ b)
    (enough : a ≤ spanTime ts) :
    ∃ u v, ts=u++v ∧ a≤spanTime u ∧ spanTime u≤a+b := by
  induction ts generalizing a with
  | nil => exact (ha.not_ge (by simpa [spanTime] using enough)).elim
  | cons t ts ih =>
    have p := small t List.mem_cons_self
    change a ≤ -log (1-t)+spanTime ts at enough
    by_cases cut : a ≤ -log (1-t)
    · exact ⟨[t],ts,rfl,by simpa [spanTime] using cut,by simp [spanTime];linarith⟩
    obtain ⟨u,v,h,lo,hi⟩ := ih (sub_pos.mpr (lt_of_not_ge cut))
      (fun x hx => small x (List.mem_cons_of_mem _ hx)) (by linarith)
    refine ⟨t::u,v,by rw [h];rfl,?_,?_⟩
    · change a ≤ -log (1-t)+spanTime u
      linarith
    change -log (1-t)+spanTime u ≤ a+b
    linarith

theorem span_collect (ha : 0<a) (hb : 0≤b) (small : ∀ t ∈ ts, -log (1-t) ≤ b)
    (enough : (m:ℝ)*(a+b) ≤ spanTime ts) :
    ∃ B : List (List ℝ), ∃ L : List ℝ, ts=B.flatten++L ∧ B.length=m ∧
      spanTime L ≤ spanTime ts-m*a ∧
      ∀ u ∈ B, a≤spanTime u ∧ spanTime u≤a+b := by
  induction m generalizing ts with
  | zero => exact ⟨[],ts,rfl,rfl,by simp,by simp⟩
  | succ m ih =>
    push_cast at enough
    obtain ⟨u,v,h,lo,hi⟩ := span_cell ha small (by nlinarith [Nat.cast_nonneg (α:=ℝ) m])
    have eq : spanTime ts=spanTime u+spanTime v := by rw [h,time_add]
    obtain ⟨B,L,g,size,tail,cells⟩ := ih (ts:=v) (fun x hx =>
      small x (by rw [h];exact List.mem_append_right _ hx)) (by linarith)
    refine ⟨u::B,L,by rw [List.flatten_cons,List.append_assoc,← g,h],by simp [size],?_,?_⟩
    · push_cast
      linarith
    intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · exact ⟨lo,hi⟩
    exact cells _ ht

theorem span_partition (hl : 100≤ℓ) (hN : N=2^ℓ) (hk : k=16*N) (hr : r=N^100)
    (hn : ℓ^2 ≤ n) (upper : n≤N) (range : StepRange r ts)
    (time : spanTime ts=n*log 2) :
    ∃ (m : ℕ) (B : List (List ℝ)) (L : List ℝ), 0 < m ∧ m ≤ N ∧
      ts=B.flatten++L ∧ B.length=k*m ∧ spanTime L ≤ 3 ∧
      (∀ u∈B, 1/(k:ℝ) ≤ spanTime u ∧ spanTime u ≤ 1/(k:ℝ)+(1/(k:ℝ))^2) ∧
      (2:ℝ)^(-(16*(ℓ:ℝ))) * (2*((m:ℝ)+1))^2 * (4*(k:ℝ)^3)^3 ≤ 1/2 := by
  obtain ⟨m,mp,mn,e,f⟩ := minute_count hl hN hk hn upper
  have kp : 0 < k := by rw [hk,hN];positivity
  have small := span_unit (fine_enough hl hN hk hr) kp range
  obtain ⟨B,L,h,len,u,v⟩ := span_collect (by positivity : 0<1/(k:ℝ))
    (by positivity) small (m:=k*m) (by rw [time,Nat.cast_mul];exact e)
  rw [Nat.cast_mul,time] at u
  exact ⟨m,B,L,mp,mn,h,len,by linarith,v,fee_room hl hN hk mn⟩

end ThinMatmul.Border.Refresh
