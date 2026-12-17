import ThinMatmul.BoundedBank
import ThinMatmul.PowerDigits
import ThinMatmul.GroupedRectLink

/-! Tensor powers of a linear register network with arbitrary digit ports. -/
namespace ThinMatmul.PowerDigits
open Lean.Grind ScanCircuit Transpose GroupedRect BoundedBank
universe w
variable {K : Type w} [CommRing K] {A B : Type} {X Y : Nat → Type}

def tensor (b : Axis B Y) (a : Axis A X) (F : B → A → K) :
    (t : Nat) → Y t → X t → K
  | 0, _, _ => 1
  | t+1, i, j => F (b.split t i).1 (a.split t j).1 *
      tensor b a F t (b.split t i).2 (a.split t j).2

variable (b : Axis B Y) (a : Axis A X) (F : B → A → K)
  (C : Network K A B)

private def digit (a : Axis A X) : Renaming A (X 1) where
  to i := a.join 0 i a.unit
  back j := (a.split 0 j).1
  first i := by rw [a.proj]
  second j := by rw [← a.single (a.split 0 j).2,a.back]

omit [CommRing K] in
private theorem parallel {P : Type} {ok : K → Prop} [DecidableEq P]
    (s : Schedule P) (nd : s.entries.Nodup) (C : Network K A B)
    (h : Allowed ok C.gates) : Allowed ok (repeatNetwork s nd C).gates := by
  intro c i hi
  obtain ⟨j,_,mem⟩ := List.mem_flatMap.mp hi
  obtain ⟨g,hg,eq⟩ := List.mem_map.mp mem
  cases g <;> simp [tagged] at eq
  obtain ⟨rfl,rfl⟩ := eq
  exact h _ _ hg

variable {permit : K → Prop} (hc : Allowed permit C.gates)

include hc in
private theorem single (ok : ∀ U i, C.eval U i = sumOn a.base.entries (fun j => F i j * U j)) :
    ∃ N : Network K (X 1) (Y 1), N.cost ≤ C.cost ∧ Allowed permit N.gates ∧
      ∀ U i, N.eval U i = sumOn (a.items 1).entries (fun j => tensor b a F 1 i j * U j) := by
  refine ⟨(digit a).rename (digit b) C,Nat.le_of_eq (Renaming.cost ..),hc,?_⟩
  intro U i
  rw [Renaming.eval,ok,a.sum_join]
  apply MultiTensor.congr_sum
  intro j _
  simp only [digit,Function.comp_apply,a.unit_list,sumOn_cons,sumOn_nil,
    Semiring.add_zero,tensor,a.proj,Semiring.mul_one]

include hc in
/-- Apply the previous network independently for every first digit.
Then apply C for every remaining output tuple. Port changes are free. -/
private theorem step (ok : ∀ U i, C.eval U i = sumOn a.base.entries (fun j => F i j * U j))
    (t : Nat) (P : Network K (X t) (Y t))
    (hp : Allowed permit P.gates)
    (prev : ∀ U i, P.eval U i = sumOn (a.items t).entries (fun j => tensor b a F t i j * U j)) :
    ∃ N : Network K (X (t+1)) (Y (t+1)),
      N.cost = a.base.size * P.cost + b.base.size ^ t * C.cost ∧ Allowed permit N.gates ∧
      ∀ U i, N.eval U i =
        sumOn (a.items (t+1)).entries (fun j => tensor b a F (t+1) i j * U j) := by
  classical
  let L := repeatNetwork a.base a.distinct P
  let R := repeatNetwork (b.items t) (b.nd t) C
  let Q := (Renaming.swap (Y t) A).rename (Renaming.swap (Y t) B) R
  refine ⟨(a.combine t).rename (b.combine t) (Link.link L Q),?_,?_,?_⟩
  · unfold Q L R
    rw [Renaming.cost,Link.cost,Renaming.cost,repeat_cost,repeat_cost,b.size]
  · exact BoundedBank.link L Q (parallel a.base a.distinct P hp) (parallel (b.items t) (b.nd t) C hc)
  intro U i
  unfold Q L R
  rw [Renaming.eval,Link.eval,Renaming.eval]
  simp only [Renaming.swap,Axis.combine,Prod.swap]
  rw [repeat_eval,ok,a.sum_join]
  apply MultiTensor.congr_sum
  intro j _
  simp only [Prod.swap,slice,Function.comp_apply,repeat_eval,prev,tensor,a.proj]
  rw [MultiTensor.mul_sum]
  apply MultiTensor.congr_sum
  intro k _
  rw [Semiring.mul_assoc]

/-- At depth zero the sole input still incurs one scatter. -/
private theorem unit_network :
    ∃ N : Network K (X 0) (Y 0), N.cost ≤ 1 ∧ Allowed permit N.gates ∧
      ∀ U i, N.eval U i = sumOn (a.items 0).entries (fun j => tensor b a F 0 i j * U j) := by
  let N : Network K (X 0) (Y 0) :=
    { Reg := Unit
      eqReg := inferInstance
      regs := Dense.one
      distinct := by simp [Dense.one]
      inputs := a.items 0
      outputs := b.items 0
      inDistinct := a.nd 0
      outDistinct := b.nd 0
      input := fun _ => ()
      output := fun _ => ()
      gates := [] }
  refine ⟨N,?_,?_,?_⟩
  · change (a.items 0).size + 0 ≤ 1
    rw [a.size]; exact Nat.le_refl _
  · intro c j h; contradiction
  · intro U i
    change scatter (fun _ => ()) U (a.items 0).entries () = _
    rw [a.unit_list]
    change 0 + U a.unit = _
    simp only [sumOn_cons,sumOn_nil,tensor,Semiring.one_mul,Semiring.add_zero,
      AddCommMonoid.zero_add]

private theorem price {m n c p t : Nat}
    (h : p ≤ (t+1)*c*(max m n)^t) :
    m*p + n^(t+1)*c ≤ (t+2)*c*(max m n)^(t+1) := by
  rw [Nat.succ_mul (t+1) c,Nat.add_mul]
  apply Nat.add_le_add
  · apply Nat.le_trans (Nat.mul_le_mul (Nat.le_max_left m n) h)
    rw [Nat.pow_succ]
    exact Nat.le_of_eq (by ac_rfl)
  · rw [Nat.mul_comm c]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_max_right m n) _)

include hc in
theorem network_succ
    (ok : ∀ U i, C.eval U i = sumOn a.base.entries (fun j => F i j * U j)) (t : Nat) :
    ∃ N : Network K (X (t+1)) (Y (t+1)),
      N.cost ≤ (t+1)*C.cost*(max a.base.size b.base.size)^t ∧ Allowed permit N.gates ∧
      ∀ U i, N.eval U i =
        sumOn (a.items (t+1)).entries (fun j => tensor b a F (t+1) i j * U j) := by
  induction t with
  | zero =>
    rw [Nat.pow_zero,Nat.mul_one,Nat.one_mul]
    exact single b a F C hc ok
  | succ t ih =>
    obtain ⟨P,h,hp,prev⟩ := ih
    obtain ⟨N,cost,clean,eval⟩ := step b a F C hc ok _ P hp prev
    exact ⟨N,by rw [cost]; exact price h,clean,eval⟩

include hc in
theorem network_allowed
    (ok : ∀ U i, C.eval U i = sumOn a.base.entries (fun j => F i j * U j)) (t : Nat) :
    ∃ N : Network K (X t) (Y t),
      N.cost ≤ (if t = 0 then 1 else t*C.cost*(max a.base.size b.base.size)^(t-1)) ∧ Allowed permit N.gates ∧
      ∀ U i, N.eval U i = sumOn (a.items t).entries (fun j => tensor b a F t i j * U j) := by
  cases t with
  | zero => exact unit_network b a F
  | succ t =>
    rw [ite_eq_right (Nat.succ_ne_zero t),Nat.succ_sub_one]
    exact network_succ b a F C hc ok t

theorem network
    (ok : ∀ U i, C.eval U i = sumOn a.base.entries (fun j => F i j * U j)) (t : Nat) :
    ∃ N : Network K (X t) (Y t),
      N.cost ≤ (if t = 0 then 1 else t*C.cost*(max a.base.size b.base.size)^(t-1)) ∧
      ∀ U i, N.eval U i = sumOn (a.items t).entries (fun j => tensor b a F t i j * U j) := by
  obtain ⟨N,h,_,ev⟩ := network_allowed b a F C (permit:=fun _ => True)
    (fun _ _ _ => True.intro) ok t
  exact ⟨N,h,ev⟩

end ThinMatmul.PowerDigits
