import BorderBinary

/-! A split can act on a dot of any width W. Crop only the incomplete
group. Reversing the two readers reverses the interval order. -/
set_option autoImplicit false
set_option maxHeartbeats 660000
noncomputable section
namespace ThinMatmul.Border
open Polynomial
universe u
variable {K : Type u} [Field K] {A B D : Tensor K} {p a b c r : ℕ}

theorem Deg.swap_sum (A B : Tensor K) : Deg (A.sum B) (B.sum A) := by
  refine Deg.select Sum.swap Sum.swap Sum.swap ?_
  rintro (_|_) (_|_) (_|_) <;> rfl

def Tri.reverse (f : Tri A B D) : Tri A.mirror D.mirror B.mirror where
  low := ⟨f.high.x,f.high.z,f.high.y⟩
  high := ⟨f.low.x,f.low.z,f.low.y⟩
  left x y z := (Tensor.mirror_form ..).trans (f.right x z y)
  right x y z := (Tensor.mirror_form ..).trans (f.left x z y)
  zero x y z := (Tensor.mirror_form ..).trans (f.zero x z y)

@[reducible] def turn (sw : Bool) (A : Tensor K) := if sw then A.mirror else A

theorem Tri.turn_split (f : Tri A B D) (sw : Bool) (m n l : ℕ) :
    Deg ((turn sw A).prod (convolution K (m+n) l))
      (((turn sw B).prod (convolution K m l)).sum ((turn sw D).prod (convolution K n l))) := by
  cases sw
  · exact f.split m n l
  · rw [Nat.add_comm m n]
    exact (f.reverse.split n m l).trans (Deg.swap_sum ..)

@[reducible] def plain (K : Type u) [Field K] (a b : ℕ) : Tensor K where
  L := Fin (a+1)
  M := Fin b
  R := Fin (b+a)
  val i j k := if j.val + i.val = k.val then 1 else 0

theorem plain_rank (K : Type u) [Field K] (a b : ℕ) :
    Ranked (b+a) (plain K a b) := by
  have eq : a+1+b-1 = b+a := by omega
  refine ((convolution_rank K (a+1) b).mono eq.le).transfer ?_
  refine Deg.select id id (Fin.cast eq.symm) ?_
  intro x y z
  simp [add_comm]

theorem turn_rank {r : ℕ} (h : Ranked r A) (sw : Bool) : Ranked r (turn sw A) := by
  cases sw
  · exact h
  · exact h.mirror

@[reducible] def packet (K : Type u) [Field K] (W H L : ℕ) :=
  (dot K W).prod (convolution K H L)

theorem issue (K : Type u) [Field K] (sw : Bool) (a b W H L : ℕ) {p g : ℕ} (cap : p*g ≤ W) :
    Deg ((turn sw (plain K a b)).prod (packet K W H L))
      (((turn sw (root K p a b)).prod (convolution K H L)).prod (dot K g)) := by
  cases sw
  all_goals
    refine Deg.select (fun i => (i.1.1,(),i.1.2))
      (fun j => (j.1.1.2,pack cap j.1.1.1 j.2,j.1.2))
      (fun k => (k.1.1.2,pack cap k.1.1.1 k.2,k.1.2)) ?_
    rintro ⟨⟨i,x⟩,_⟩ ⟨⟨⟨u,j⟩,y⟩,m⟩ ⟨⟨⟨v,k⟩,z⟩,n⟩
    simp only [turn,Tensor.prod,Tensor.mirror,
      root,plain,packet,dot,pack_eq]
    split_ifs <;> simp <;> grind

def divmod (p g : ℕ) : Fin (p*g) ≃ Fin p × Fin g :=
  (Fintype.equivFinOfCardEq (by simp)).symm

theorem restore (K : Type u) [Field K] (sw : Bool) (a b H L p g : ℕ) :
    Deg (((turn sw (root K p a b)).prod (convolution K H L)).prod (dot K g))
      ((turn sw (plain K a b)).prod (packet K (p*g) H L)) := by
  cases sw
  all_goals
    refine Deg.select (fun i => ((i.1,i.2.2),()))
      (fun j => ((((divmod p g j.2.1).1,j.1),j.2.2),(divmod p g j.2.1).2))
      (fun k => ((((divmod p g k.2.1).1,k.1),k.2.2),(divmod p g k.2.1).2)) ?_
    rintro ⟨i,_,x⟩ ⟨j,m,y⟩ ⟨k,n,z⟩
    have eq : m = n ↔ (divmod p g m).1 = (divmod p g n).1 ∧
        (divmod p g m).2 = (divmod p g n).2 := by
      rw [← Prod.ext_iff,(divmod p g).apply_eq_iff_eq]
    simp only [turn,Tensor.prod,Tensor.mirror,
      root,plain,packet,dot,eq]
    split_ifs <;> simp <;> grind

theorem packet_split (K : Type u) [Field K] (sw : Bool) (size : (p+1)*r = b+c+a)
    (W m n L : ℕ) :
    Deg ((turn sw (plain K a (b+r))).prod (packet K W (m+n) L))
      (((turn sw (plain K a b)).prod (packet K ((p+2)*(W/(p+1))) m L)).sum
        ((turn (!sw) (plain K a c)).prod (packet K (1*(W/(p+1))) n L))) := by
  have first := issue K sw a (b+r) W (m+n) L (Nat.mul_div_le W (p+1))
  have cut := ((binary K size).turn_split sw m n L).branch (dot K (W/(p+1)))
  refine first.trans (cut.trans (Deg.sum (restore K sw a b m L (p+2) _) ?_))
  cases sw
  · exact restore K true a c n L 1 _
  · exact restore K false a c n L 1 _
end ThinMatmul.Border
