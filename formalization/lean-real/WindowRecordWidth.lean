import WindowRecordProgram

/-! Bounds for both mixed-radix address calculations, including empty
digits, and the signed bit ledger for the coefficient programs. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option exponentiation.threshold 16000
namespace ThinMatmul.IntegralAlgebra.Recover.Radix
open PackedBranch (Job Shapes Dots Plan)
open PackedBranch.Parallel (Flow Method capacity cash)
open ReaderSwap (p width rounded next chunk mult)
open Modular
open Cascade.Compile (Poly)
attribute [local instance high] wired
variable {m n d s N D : ℕ} {hm : 0 < m} {jobs : List Job} {F G : Shapes s}
    {V W : Dots} {q : Plan s jobs F G} {j : Job}

def short (N : ℕ) := 2*N + (N^2+1) + N^94 + 8
def ordinal (N : ℕ) := let a := short N * short N; a*a + N^1001 + 8

/-- Arithmetic on port numbers is charged at the square of a common
length bound. Reading and writing signed values is billed separately. -/
def unitFee (N : ℕ) := 3*(N^30+2)+16*(ordinal N)^2

theorem unitFee_poly : Poly unitFee := by
  have n := Poly.linear
  have c := Poly.constant
  have t : Poly short := ((((c 2).mul n).add ((n.power 2).add (c 1))).add (n.power 94)).add (c 8)
  have u := t.mul t
  have d : Poly ordinal := ((u.mul u).add (n.power 1001)).add (c 8)
  exact ((c 3).mul ((n.power 30).add (c 2))).add ((c 16).mul (d.power 2))

theorem ledger (z : Method (K hm) j) (hn : 513 ≤ N) (sm : j.p+1 ≤ N^2)
    {x : K hm} (t : Charge.Ticket (Charge.work z) x) :
    ∃ c, Charge.Ledger t.ops t.raw.val c ∧
      c+t.ops*(16*(ordinal N)^2) ≤ t.ops * unitFee N := by
  obtain ⟨c,h⟩ := t.trace
  refine ⟨c,h,?_⟩
  rw [unitFee,Nat.mul_add]
  exact Nat.add_le_add_right (h.bits (t.paid.trans (Charge.work_bound z hn sm))) _

def Sizes (N : ℕ) (z : Method (K hm) j) (w : ℕ) :=
  let k := z.n
  let e := z.second
  let r := rounded e k w
  let O := ordinal N
  k+1 ≤ O ∧ p e k+1 ≤ O ∧ w ≤ O ∧ r ≤ O ∧ (k+1)*p e k ≤ O ∧
  j.b+j.r+j.a ≤ O ∧ j.b+j.c+j.a ≤ O ∧ chunk e k ≤ O ∧ capacity e k w ≤ O ∧
  (j.b+j.r+j.a)*capacity e k w ≤ O ∧ incoming z w (lenY j) ≤ O ∧
  incoming z w (lenZ j) ≤ O ∧
  ∀ b, width e b k ≤ O ∧ ReaderSwap.returned e b k ≤ O ∧
    next e b k r ≤ O ∧ cash e b k w ≤ O

theorem sizes (z : Method (K hm) j) (w : ℕ)
    (tiny : j.p+1 ≤ N^2) (sm : j.b+j.r+j.a ≤ 2*N) (sw : w ≤ N^94)
    (fit : VectorBranch.Routed.Fits (N^1001) (n^29) z w) : Sizes N z w := by
  let S := short N
  let e := z.second
  let k := z.n
  have pos : 0 < S := by unfold S short; omega
  have p1 : p e k ≤ N^2 := z.count.le.trans tiny
  have pk : p e k+1 ≤ S := by unfold S short; omega
  have pk' : p e k ≤ S := by omega
  have kn : k+1 ≤ S := (ReaderSwap.apart z.pos).trans_le pk'
  have m1 : j.b+j.r+j.a ≤ S := by unfold S short; omega
  have wk : w ≤ S := by unfold S short; omega
  have rw : rounded e k w ≤ S := (ReaderSwap.round_loss z.pos e w).1.trans wk
  have s₁ : S ≤ S*S := Nat.le_mul_of_pos_left _ pos
  have s₂ : S*S ≤ S*S*(S*S) := Nat.le_mul_of_pos_left _ (Nat.mul_pos pos pos)
  have s₃ : S*S*(S*S) ≤ ordinal N := (Nat.le_add_right ..).trans (Nat.le_add_right ..)
  have mid := s₂.trans s₃
  have low := s₁.trans mid
  have a : ReaderSwap.a0 e k + ReaderSwap.a1 e k ≤ S*S :=
    (ReaderSwap.sizes e k).le.trans (Nat.mul_le_mul pk' kn)
  have c : chunk e k ≤ S*S*(S*S) :=
    Nat.mul_le_mul ((Nat.le_add_right ..).trans a) ((Nat.le_add_left ..).trans a)
  have cap : capacity e k w ≤ S*S*(S*S) := Nat.mul_le_mul (Nat.mul_le_mul kn pk') (wk.trans s₁)
  have shape : p e k*j.r = j.b+j.c+j.a := by unfold e k; rw [z.count,j.size]
  have ly := local_size z w (j.b+j.r) (lenY j) (by
    simp only [lenY,ite_true,Bool.false_eq_true,ite_false]
    rw [Nat.mul_add _ j.b,z.count,j.size]
    ring)
  have lz := local_size z w (j.b+j.r+j.a) (lenZ j) (by
    simp only [lenZ,ite_true,Bool.false_eq_true,ite_false]
    rw [Nat.mul_add _ (j.b+j.r) j.a,Nat.mul_add _ j.b j.r,z.count,j.size]
    ring)
  have room := fit.2.trans (show N^1001 ≤ ordinal N from
    (Nat.le_add_left ..).trans (Nat.le_add_right ..))
  refine ⟨kn.trans low,pk.trans low,wk.trans low,rw.trans low,
    (Nat.mul_le_mul kn pk').trans mid,m1.trans low,
    shape.ge.trans ((Nat.mul_le_mul pk' (show j.r ≤ S by omega)).trans mid),
    c.trans s₃,cap.trans s₃,room,
    ly.trans ((Nat.mul_le_mul_right _ (Nat.le_add_right _ j.a)).trans room),lz.trans room,?_⟩
  intro b
  have wd : width e b k ≤ S*S := by unfold width;split <;> omega
  have mt : mult e b k ≤ S := by unfold mult;split <;> omega
  have ret : ReaderSwap.returned e b k ≤ S*S := Nat.mul_le_mul kn mt
  exact ⟨wd.trans mid,ret.trans mid,(Nat.mul_le_mul
    ((Nat.div_le_self ..).trans (rw.trans s₁)) ret).trans s₃,
      (Nat.mul_le_mul (Nat.mul_le_mul kn rw) (mt.trans s₁)).trans s₃⟩

theorem size_inputs (f : Flow (K hm) s W q V) (ready : VectorBranch.Routed.Ready n f) :
    ∀ r ∈ sequences hm f, r.job ∈ jobs ∧ ∀ i, r.widths i ≤ n^94 := by
  induction f with
  | done | sort => simp [sequences]
  | fork a g ih =>
    erw [VectorBranch.Routed.Ready.eq_def] at ready
    intro r h
    rw [sequences] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨List.mem_cons_self,fun i => (ready.1 i).1⟩
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h
    obtain ⟨job,l⟩ := ih i (ready.2 i) r hi
    exact ⟨List.mem_cons_of_mem _ job,l⟩

end ThinMatmul.IntegralAlgebra.Recover.Radix
