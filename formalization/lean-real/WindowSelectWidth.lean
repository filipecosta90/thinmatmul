import WindowSelectNumbers

/-! A common bit width for input and output products, both operands
of the financing division and every intermediate dot length. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 48000
namespace ThinMatmul.LiveCap.Inventory.Meter
open PackedBranch (Job Shapes Dots Plan Pooled Pools returned)
open PackedBranch.Parallel (Flow)
open IntegralAlgebra (K)
open Adaptive (cfg)
variable {m n d s B N : ℕ} {hm : 0 < m} {jobs : List Job} {F G : Shapes s}
    {V W : Dots} {q : Plan s jobs F G} {z : Adaptive}

def nodes (B : ℕ) :
    {jobs : List Job} → {F G : Shapes s} → {q : Plan s jobs F G} → {V : Dots} →
    Flow (K hm) s W q V → Prop
  | _,_,_,_,V,.done _ => ∀ i, V i < B ∧ W i < B
  | _,_,_,_,V,.fork f g =>
    (∀ i, V i < B ∧ f.entry i < B) ∧ ∀ h, nodes B (g h)
  | _,_,_,_,_,.sort _ _ => False

theorem stage_sizes (f : Flow (K hm) s W q V) (st : ClockPlan.Stable q)
    (h : ∀ i, entries s jobs (V i) < B) : nodes B f := by
  induction f with
  | done r =>
    rw [nodes]
    intro i
    have t := h i
    simp only [entries,List.length_nil,mul_zero,pow_zero,one_mul] at t
    exact ⟨t,(read_length r i).2.trans_lt t⟩
  | sort => contradiction
  | @fork j V l G a tail f g ih =>
    rw [nodes]
    constructor
    · intro i
      have b := (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans_lt (h i)
      exact ⟨b,(read_length f.openAt i).2.trans_lt b⟩
    · intro k
      apply ih k (st k)
      intro i
      refine lt_of_le_of_lt ?_ (h i)
      rw [entries,entries,List.length_cons,Nat.mul_succ,pow_add,mul_assoc]
      exact Nat.mul_le_mul_left _ (leave_le a f k i)

def bits (N : ℕ) := 35890*N+1

theorem fit_bits {x e : ℕ} (he : e ≤ 35890) (h : x ≤ N^e) : x < 2^(bits N) := by
  have t := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=N)).le e
  rw [← pow_mul,mul_comm] at t
  exact (h.trans (t.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right N he)))).trans_lt
    (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))

theorem selector_width (hm : 0 < m) (u : Site n d s jobs V)
    (mark : Marked (cfg n z) u.chunk q) {x : Pools} (ok : Pooled jobs (n^50) V x)
    (room : 2^(n*d) ≤ N) :
    let B := 2^(bits N)
    (∀ i l, l.Sublist jobs →
      PackedBranch.inputs l i < B ∧ PackedBranch.outputs l i < B ∧
      (n^50-1)*(V i * PackedBranch.outputs l i) < B ∧ n^50 * PackedBranch.inputs l i < B) ∧
    ∃ f : Flow (K hm) s (returned jobs (n^50) V) q u.kept,
      (choose hm u.hn z q V (n^50)).1 = some ⟨u.kept,u.fits,f⟩ ∧ nodes B f := by
  constructor
  · intro i l h
    obtain ⟨a,b,c,e⟩ := products u mark room i l h
    exact ⟨fit_bits (by decide) a,fit_bits (by decide) b,fit_bits le_rfl c,fit_bits (by decide) e⟩
  obtain ⟨_,_,_,f,hf,_⟩ := ticket_checked hm u mark ok room
  refine ⟨f,hf,stage_sizes f mark.stable fun i => ?_⟩
  exact fit_bits (e:=18944) (by decide) ((Nat.mul_le_mul_left _ (u.fits i)).trans
    (inventory u mark room i).2.2.1)

end ThinMatmul.LiveCap.Inventory.Meter
