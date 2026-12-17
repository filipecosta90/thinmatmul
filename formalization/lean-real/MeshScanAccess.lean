import MeshScanGuard

/-! Arithmetic sizes for instruction decoding and the final tests. The
upper bound includes all proper suffixes, regardless of success of the
original record. -/
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option exponentiation.threshold 2048
set_option maxRecDepth 5400
namespace ThinMatmul.Aspect.Mesh
open Scale Straight WordRAM ShortListScale
open Population (ell r)
variable {n d M a b c : ℕ} {ad : Filtered 150001}

namespace GuardCost
variable {t : Token} {u : Item} {l : List Token} {k p x y : ℕ}

private theorem dim (hx : x ≤ preCap M k) (h : k≤11) (hy : y ≤ window M) :
    x*y ≤ 2^lane M := by
  have w : 6000000*k+2 ≤ 2^27 := by omega
  have h' : Sized M 27 (6000000*k+2) := fixed w
  have h₀ : Sized M 1 (M+2) := by simp [Sized]
  have he := sized_lane (h₀.times h') (by decide)
  calc
    x*y ≤ (M+2)^(6000000*k+2) := (show Sized M (6000000*k) x from hx).times (show Sized M 2 y from hy)
    _ ≤ (2^(M+2))^(6000000*k+2) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ ≤ _ := by rw [←pow_mul]; exact Nat.pow_le_pow_right (by decide) he

theorem small_dim (hx : x ≤ preCap M k) (h : k≤11) : x ≤ 2^lane M := by
  simpa only [mul_one] using dim hx h ((show 1≤3 by decide).trans (extras M).1)

def lookups (u : Item) (t : Token) :=
  [u.a,u.b,u.c,t.a*u.a,t.b*u.b,t.c*u.c,u.plan.length] ++ u.plan.args

theorem lookups_bits (h : t.Small (window M)) (ok : u.Safe M k) (hk : k ≤ 11) :
    (lookups u t).length ≤ 117 ∧ ∀ v ∈ lookups u t, v ≤ 2^lane M := by
  have e : u.plan.length ≤ 2^lane M := sized_bits (fixed (K:=4)
    ((ok.count.trans hk).trans (by decide))) (by decide)
  refine ⟨?_,?_⟩
  · have a := u.plan.args_length
    have b := ok.count
    simp only [lookups,List.length_append,List.length_cons,List.length_nil]
    omega
  simp only [lookups,List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,
    false_implies,forall_const,and_true]
  rw [mul_comm t.a,mul_comm t.b,mul_comm t.c]
  exact ⟨⟨small_dim ok.left hk,small_dim ok.middle hk,small_dim ok.right hk,
    dim ok.left hk h.2.1,dim ok.middle hk h.2.2.1,dim ok.right hk h.2.2.2.1,e⟩,
    fun v hv => small_dim (ok.args v hv) hk⟩

def data (M : ℕ) (t : Token) (l : List Token) :=
  comparisons t ++ ((parse M l).map (fun u => lookups u t)).getD []

theorem data_bits {pre : List Token} (h : pre++t::l ∈ records (window M)) :
    (data M t l).length ≤ 136 ∧ ∀ v ∈ data M t l, v ≤ 2^lane M := by
  have e := records_exact.mp h
  have p : t.Small (window M) := e.2 _ (List.mem_append_right _ List.mem_cons_self)
  have q : ∀ v ∈ l, v.Small (window M) :=
    fun v v' => e.2 _ (List.mem_append_right _ (List.mem_cons_of_mem _ v'))
  have len := e.1
  rw [List.length_append,List.length_cons] at len
  obtain ⟨count,bits⟩ := comparisons_bits p
  unfold data
  cases hp : parse M l with
  | none =>
    simp only [Option.map_none,Option.getD_none,List.append_nil]
    exact ⟨by omega,bits⟩
  | some u =>
    obtain ⟨n,b⟩ := lookups_bits p (safe_parse q hp) (by omega)
    simp only [Option.map_some,Option.getD_some,List.length_append,List.forall_mem_append]
    exact ⟨by omega,bits,b⟩

def comparisonsCost (M : ℕ) (k : ℕ) :=
  (k+512)*(lane M+1)^4

theorem guard_price (h : k≤136) : comparisonsCost M k ≤ primitiveFee M := by
  have p : Sized M 10 (k+512) := fixed (by omega)
  have z : Sized M 120 (lane M) := le_rfl
  have one : Sized M 120 1 := fixed (by decide)
  exact ((p.times ((z.plus one).power 4)).more (by decide : 10+(120+1)*4≤1000))

theorem billed {pre : List Token} (h : pre++t::l ∈ records (window M)) :
    comparisonsCost M (data M t l).length ≤ primitiveFee M ∧
    ∀ x ∈ data M t l, x ≤ 2^lane M :=
  ⟨guard_price (data_bits h).1,(data_bits h).2⟩

end GuardCost

end ThinMatmul.Aspect.Mesh
