import ThinMatmul.BlockVariance
import OrderSample
import ThinMatmul.SingleRunOrders

/-! Total number of Fourier factors. We count repetitions in the
schedule, although repeated lengths can share a single padded order. -/
namespace ThinMatmul.SmoothOrders
open Population SingleRun
variable {n d M H p : ℕ}

def charge (w : ℕ → ℕ) (l : ℕ) := (w l).primeFactors.card

private theorem total_bits (l : List ℕ) (w : ℕ → ℕ) (k : ℕ)
    (entries : ∀ s ∈ l, 0 < s ∧ charge w s*k ≤ Nat.log 2 s+(26*k+2)*k) :
    (l.map (charge w)).sum*k ≤ Nat.log 2 l.prod + l.length*((26*k+2)*k) := by
  have budget : 2^(l.map (Nat.log 2)).sum ≤ l.prod ∧
      (l.map (charge w)).sum*k ≤ (l.map (Nat.log 2)).sum + l.length*((26*k+2)*k) := by
    induction l with
    | nil => simp
    | cons s ss ih =>
      obtain ⟨a,b⟩ := ih (fun r hr => entries r (List.mem_cons_of_mem _ hr))
      obtain ⟨hs,le⟩ := entries s List.mem_cons_self
      simp only [List.map_cons,List.sum_cons,List.prod_cons,List.length_cons,pow_add]
      rw [Nat.add_mul,Nat.succ_mul]
      exact ⟨Nat.mul_le_mul (Nat.pow_log_le_self 2 hs.ne') a,by omega⟩
  exact budget.2.trans (Nat.add_le_add_right (Nat.le_log_of_pow_le (by decide) budget.1) _)

theorem packed_factors (a : Three n d M) (hn : 513 ≤ n) (hm : M^2 ≤ n)
    (hd : n*r n*ell n ≤ d) (hu : d ≤ n^5)
    (w : ℕ → ℕ) (digits : ∀ s ∈ transforms n a.lists,
      0 < s ∧ charge w s*ell n ≤ Nat.log 2 s+(26*ell n+2)*ell n) :
    ((transforms n a.lists).map (charge w)).sum ≤ 11500*(n*d) := by
  have pos := ell_pos n
  obtain ⟨len,prod⟩ := order_budget a (by omega) hm hd hu
  apply Nat.le_of_mul_le_mul_right _ pos
  refine (total_bits _ w _ digits).trans ?_
  have bits := Nat.log_mono_right (b:=2) prod
  rw [Nat.log_pow (by decide : 1 < 2)] at bits
  have overhead : (transforms n a.lists).length*((26*ell n+2)*ell n) ≤ 756*(n*d*ell n) := by
    calc
      _ = ((transforms n a.lists).length*ell n)*(26*ell n+2) := by ac_rfl
      _ ≤ 27*d*(28*(n*ell n)) := Nat.mul_le_mul len
        (by have h := Nat.le_mul_of_pos_left (ell n) (by omega : 0 < n); omega)
      _ = _ := by ring
  rw [Nat.mul_assoc 11500]
  omega

/-- Deduplicate only for the choice of orders. Both possible root
lengths are included. The neutral convolutions need no transform. -/
def needed (n : ℕ) (gs : Lists) : Finset ℕ :=
  insert (2^n) (insert (2^(n+1)) ((transforms n gs).toFinset.erase 1))

theorem needed_shape {gs : Lists} {s : ℕ} (hs : s ∈ needed n gs) :
    TransformLength n (ell n) s := by
  simp only [needed,Finset.mem_insert,Finset.mem_erase,List.mem_toFinset] at hs
  rcases hs with h|h|⟨ne,h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  obtain ⟨l,_,hl⟩ := List.mem_flatMap.mp h
  simp only [calls,SingleRun.orders,List.mem_append,List.mem_map] at hl
  have leg (j : Fin 3) (h : ∃ i ∈ List.range (columns (radix n) l), out n l j i = s) :
      TransformLength n (ell n) s := by
    obtain ⟨i,_,rfl⟩ := h
    exact Or.inr (Or.inr ⟨_,right n l j i,Nat.pos_of_ne_zero (fun e =>
      ne (empty_length e).2.2), (positive n l j i).2,rfl⟩)
  rcases hl with (h|h)|h
  · exact leg 0 h
  · exact leg 1 h
  · exact leg 2 h

def lengthAt (n : ℕ) (gs : Lists) (i : needed n gs) := i.val

def paddedAt {gs : Lists} (w : needed n gs → ℕ) (s : ℕ) :=
  if h : s ∈ needed n gs then w ⟨s,h⟩ else 1

private theorem estimate {gs : Lists} (hn : 513 ≤ n) (w : needed n gs → ℕ)
    (le : ∀ i : needed n gs, charge (paddedAt w) i.val*ell n ≤ Nat.log 2 i.val+(26*ell n+2)*ell n)
    (i : needed n gs) (root : i.val ≤ 2^(n+1)) :
    charge (paddedAt w) i.val ≤ 30*n := by
  have log := Nat.log_mono_right (b:=2) root
  rw [Nat.log_pow (by decide : 1 < 2)] at log
  have squares := BlockVariance.logarithm hn
  have k := ell_pos n
  have bound := le i
  have one := Nat.le_mul_of_pos_right (charge (paddedAt w) i.val) k
  rw [Nat.add_mul, Nat.mul_assoc, ← sq (ell n)] at bound
  have el := ell_small (n:=n) (by omega)
  omega

theorem schedule_chosen (a : Three n d M) (hn : 513 ≤ n) (hm : M^2 ≤ n)
    (hd : n*r n*ell n ≤ d) (hu : d ≤ n^5) (large : 22*ell n ≤ n)
    (hh : 0 < H) (space : (n^4+1)*n^4*H ≤ 2^(n^4))
    (cap : ∀ i ∈ needed n a.lists, i ≤ H) :
    let m := Select.moduli (lengthAt n a.lists) n H
    let w := Select.padding (lengthAt n a.lists) n H
    (∀ p, Reserved n H (lengthAt n a.lists) p.val (m p) (w p)) ∧
    ∀ p, let f := charge (paddedAt (w p))
         ((transforms n a.lists).map f).sum + 2*d*(f (2^n)+f (2^(n+1))) ≤ 11620*(n*d) := by
  have range (i : needed n a.lists) : n^22 ≤ lengthAt n a.lists i ∧ lengthAt n a.lists i ≤ H :=
    ⟨transform_lower (ell_lower _) large (needed_shape i.property), cap _ i.property⟩
  let m := Select.moduli (lengthAt n a.lists) n H
  let w := Select.padding (lengthAt n a.lists) n H
  obtain ⟨spec,bits⟩ := Select.sample _ (by omega : 2 ≤ n) hh space range
  refine ⟨spec,fun p => ?_⟩
  have le (i : needed n a.lists) :
      charge (paddedAt (w p)) i.val*ell n ≤ Nat.log 2 i.val+(26*ell n+2)*ell n := by
    rw [charge,paddedAt,dite_eq_left i.property]
    exact bits p i
  have packed := packed_factors a hn hm hd hu (paddedAt (w p)) (by
    intro s hs
    by_cases trivial : s = 1
    · subst s
      have missing : 1 ∉ needed n a.lists := by
        simp only [needed,Finset.mem_insert,Finset.mem_erase]
        have a₁ : 1 < 2^n := Nat.one_lt_two_pow (by omega)
        have a₂ : 1 < 2^(n+1) := Nat.one_lt_two_pow (by omega)
        omega
      simp [charge,paddedAt,missing]
    have mem : s ∈ needed n a.lists := by simp [needed,trivial,hs]
    exact ⟨(show 0 < n^22 by positivity).trans_le (range ⟨s,mem⟩).1,le ⟨s,mem⟩⟩)
  have r₁ := estimate hn (w p) le ⟨2^n,by simp [needed]⟩
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  have r₂ := estimate hn (w p) le ⟨2^(n+1),by simp [needed]⟩ (Nat.le_refl _)
  have roots := Nat.mul_le_mul_left (2*d) (Nat.add_le_add r₁ r₂)
  rw [show 2*d*(30*n+30*n) = 120*(n*d) by ring] at roots
  exact (Nat.add_le_add packed roots).trans (by omega)

theorem schedule_orders (a : Three n d M) (hn : 513 ≤ n) (hm : M^2 ≤ n)
    (hd : n*r n*ell n ≤ d) (hu : d ≤ n^5) (large : 22*ell n ≤ n)
    (hh : 0 < H) (space : (n^4+1)*n^4*H ≤ 2^(n^4))
    (cap : ∀ i ∈ needed n a.lists, i ≤ H) :
    ∃ (m : choices n → ℕ) (w : choices n → needed n a.lists → ℕ),
      (∀ p, Reserved n H (lengthAt n a.lists) p.val (m p) (w p)) ∧
      ∀ p, let f := charge (paddedAt (w p))
           ((transforms n a.lists).map f).sum + 2*d*(f (2^n)+f (2^(n+1))) ≤ 11620*(n*d) := by
  obtain ⟨r,c⟩ := schedule_chosen a hn hm hd hu large hh space cap
  exact ⟨_,_,r,c⟩

end ThinMatmul.SmoothOrders
