import SectionThreeHalfRun

/-! Launch the first root and pass its value to the suffix, charging
the histories kept by the variable-size grid. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000
noncomputable section
namespace ThinMatmul.Border.Grow.Half
open Paired
universe u
open Real
open scoped Classical
variable {K : Type u} [Field K] {F B I n r q J k P : ℕ}
    {τ ε α ν c C : ℝ} {V : Box} {a : Tail.Jobs} {g : Chunks}

theorem launch (K : Type u) [Field K] {f : Tail.Test}
    (groups : Groups r 1 (2^n) g) (eq : code g = Tail.moves a)
    (_fine : 4 ≤ F) (time : g.length ≤ q) (pos : ∀ i, 0 < V i) (fit : 2^n*I ≤ J)
    (ready : Ready F B r I q τ ε V [] 0 g f)
    (likely : α ≤ Tail.run (1/2) (Tail.moves a) f) :
    ∃ (ι : Type) (Y : Law ι) (P : ι → Tensor K) (y : ι → Fin 3),
      Deg (pool K V J) (Y.U.full P) ∧
      Y.Sound F g.length ((I:ℝ)*2^n*V 1*V 2) I τ (1+ε) ∧
      (∀ i ∈ Y.U.keys, AtOne (P i)) ∧
      (∀ i ∈ Y.U.keys, Y.p i = (Y.U.dots i 1:ℝ)*Y.U.dots i 2) ∧
      Tracks F g.length ε α V Y y (Tail.moves a) f := by
  have one : Global.RightSize (repeated 1) 1 := ⟨rfl,rfl⟩
  obtain ⟨v,p,h,plan⟩ := groups.plan _ (fun _ => Nat.one_pos) one
  have root : Ranked (2^n) ((physical K v 0).prod (diag K 1)) := by
    simpa using (rootCost K p h).prod (show Ranked 1 (diag K 1) from Deg.refl _)
  let cost := Group.unitCost 1 (2^n) V
  let X := Law.start V I cost
  let A := (I:ℝ)*2^n*V 1*V 2
  have frame : Frame F 0 I (pool K V J) (diag K 1) τ ε A α V v X
      (fun _ => 0) [] (chance g f) := by
    rw [show A=(I:ℝ)*cost by unfold A cost Group.unitCost;push_cast;ring]
    refine ⟨(issue root fit).trans (Deg.extend _), Law.initial ..,?_,
      fun _ _ => by rw [rootExtent h];rfl⟩
    intro u _ bound
    have b := bound () (by simp [X,Law.start]) [] rfl rfl (Close.initial F pos)
    simp only [chance,eq,List.nil_append] at b
    simpa [X,Law.test,Law.start,totalWeight] using likely.trans b
  obtain ⟨ι,Y,y,out⟩ := Half.fold plan f ready frame (by omega)
  rw [zero_add,List.nil_append] at out
  have follows := out.follows
  rw [eq] at follows
  refine ⟨ι,Y,_,y,out.ranked,out.sound,fun i _ => terminal_one K (y i),?_,follows⟩
  intro i hi
  have e : extent (fun _ => 1) (y i) = 1 := by unfold extent; split <;> decide
  rw [out.price i hi,e]
  simp [Group.unitCost]

open Tail.Toss.Root (Pass occupation)

theorem pay {v : ℝ → ℝ} {σ l a₀ : ℝ}
    (groups : Groups r 1 (2^n) g) (eq : code g = Tail.moves a)
    (fine : 4 ≤ F) (time : g.length ≤ q) (pos : ∀ i, 0 < V i) (fit : 2^n*I ≤ J)
    (ready : Ready F B r I q τ ε V [] 0 g (fun b =>
       v (occupation a b)*Tail.hit (Pass n σ c C l a) b))
    (cost : (1-2*ν)*(J:ℝ) ≤ (I:ℝ)*2^n*((1-Grid.loss F)^11)^g.length)
    (err : (g.length:ℝ)*ε ≤ ν) (vn : 0 ≤ ν) (vs : 2*ν ≤ 1)
    (ok : ∀ t, 0 ≤ v t ∧ v t ≤ 1)
    (likely : α-ν ≤ Tail.run (1/2) (Tail.moves a) (fun b =>
       v (occupation a b)*Tail.hit (Pass n σ c C l a) b))
    (high : α ≤ 1) (ap : 0 ≤ a₀)
    (later : ∀ (W : Box) (m : ℕ), (I:ℝ)*survival F τ^g.length ≤ m →
      ∀ b : List Bool, b.length = (Tail.moves a).length → Pass n σ c C l a b →
      Close F g.length V W (scores a b) →
      Earn K W m P k (v (occupation a b)-a₀)) :
    Earn K V J P k (α-(a₀+4*ν)) := by
  obtain ⟨ι,Y,T,y,base,legal,one,price,near⟩ := Half.launch K groups eq fine time pos fit ready likely
  choose u cap top hist using fun i : ι => best (Tail.moves a).length
    (fun b => Pass n σ c C l a b ∧ Close F g.length V (Y.U.dots i) (scores a b))
    (fun b => v (occupation a b)) (fun _ => ok _)
  have avg : α-ν ≤ Y.test u + g.length*ε := by
    refine near u cap ?_
    intro i _ b len _ close
    change v (occupation a b) * (if Pass n σ c C l a b then 1 else 0) ≤ u i
    split
    · next yes => rw [mul_one]; exact top i b len ⟨yes,close⟩
    rw [mul_zero]; exact (cap i).1
  let A := area V J
  have nn : 0 ≤ A := by unfold A area;positivity
  have mn := sub_nonneg.mpr vs
  have low (i : ι) (hi : i ∈ Y.U.keys) :
      A*(1-2*ν)*Y.mass i ≤ area (Y.U.dots i) (Y.U.count i) := by
    have e := legal.lower i hi
    rw [Stack.price,price i hi] at e
    have delta := mul_le_mul_of_nonneg_right cost
      (show 0 ≤ (V 1:ℝ)*V 2*Y.mass i from mul_nonneg (by positivity) (legal.positive i hi))
    unfold A area
    linarith only [e,delta]
  refine combine_rows (R:=fun i => u i-a₀) base one low (mul_nonneg nn mn) legal.positive ?_ ?_
  · rw [discount,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ nn
    have bound : α - 2*ν - a₀ ≤ Y.test u - a₀*Y.total := by
      linarith only [err,avg,mul_le_of_le_one_right ap legal.cap]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left bound mn)
    linarith only [mul_le_of_le_one_right vn high, sq_nonneg ν,mul_nonneg vn ap]
  intro i hi
  rcases hist i with z|⟨b,len,⟨pass,close⟩,val⟩
  · exact free (by linarith)
  rw [←val]
  exact later _ _ (legal.inventory i hi) b len pass close

end ThinMatmul.Border.Grow.Half
end
