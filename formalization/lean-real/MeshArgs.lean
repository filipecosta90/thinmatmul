import MeshBound

/-! Dimensions, tiling counts and allowed scales of the executable
instructions. For a batch the last integer also bounds the search
for its geometric itinerary. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5200
namespace ThinMatmul.Aspect.Mesh
open Scale Straight WordRAM ShortListScale
variable {a b c d e f i j k n C B : ℕ} {s : Size} {ad : Filtered C}
  {M : Meter C ad} {x y : ℝ}

namespace Script
attribute [local csimp] Engine.amount_eq Engine.stretch_eq

def length : {a b c : ℕ} → Script C ad a b c → ℕ
  | _,_,_, .direct _ _ _ => 1
  | _,_,_, .tile w _ _ _ _ _ => w.length+1
  | _,_,_, .batch w _ _ _ _ _ _ _ => w.length+1
  | _,_,_, .orient w _ => w.length+1

def args : {a b c : ℕ} → Script C ad a b c → List ℕ
  | _,_,_, .direct a b c => [a,b,c]
  | _,_,_, @Script.tile _ _ a b c d e f i j k w _ _ _ _ _ =>
      [i,j,k,a,b,c,d,e,f] ++ w.args
  | _,_,_, @Script.batch _ _ a b c n d _ _ w _ _ _ u _ _ _ =>
      [n,d,a,b,c,u.num,u.width .y,u.width .z,u.width .x,2^(n*d)] ++ w.args
  | _,_,_, @Script.orient _ _ a b c i j k w _ => [i,j,k,a,b,c] ++ w.args

theorem args_length (p : Script C ad a b c) : p.args.length ≤ 10*p.length := by
  induction p <;> simp only [args,length,List.length_append,List.length_cons,List.length_nil] <;> omega

end Script

def Under (x : ℝ) (l : List ℕ) := ∀ a ∈ l, (a:ℝ) ≤ 2^x

theorem Under.mono {l : List ℕ} (g : Under x l) (e : x ≤ y) : Under y l :=
  fun a ha => (g a ha).trans (exp_mono e)

theorem Under.append {l r : List ℕ} (g : Under x l) (h : Under x r) : Under x (l++r) :=
  fun a ha => (List.mem_append.mp ha).elim (g a) (h a)

theorem Under.split (h : 0<a) (g : 0<b) (l : 0<c) (cost : (↑(a*c*b):ℝ) ≤ 2^x) :
    Under x [a,b,c] := by
  intro v hv
  apply le_trans _ cost
  apply (Nat.cast_le (α:=ℝ)).mpr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl
  · exact (Nat.le_mul_of_pos_right _ l).trans (Nat.le_mul_of_pos_right _ g)
  · exact Nat.le_mul_of_pos_left _ (by positivity)
  · exact (Nat.le_mul_of_pos_left _ h).trans (Nat.le_mul_of_pos_right _ g)

theorem Under.dims {p : Script C ad a b c} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (cost : (p.run.P.work:ℝ) ≤ 2^x) : Under x [a,b,c] := by
  have low := all_areas p.run.valid ha hb hc
  simp only [WordRAM.area,max_le_iff] at low
  intro v hv
  refine le_trans ?_ cost
  apply (Nat.cast_le (α:=ℝ)).mpr
  refine le_trans ?_ (show p.run.P.products ≤ p.run.P.work by unfold Bilinear.work; omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl
  · exact (Nat.le_mul_of_pos_right _ hb).trans low.1.1
  · exact (Nat.le_mul_of_pos_left _ ha).trans low.1.1
  · exact (Nat.le_mul_of_pos_left _ ha).trans low.2

theorem Under.tile {p : Script C ad d e f}
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (aa : i ≤ a*d) (bb : j ≤ b*e) (cc : k ≤ c*f)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (before : (p.run.P.work:ℝ) ≤ 2^x) (args : Under x p.args)
    (cost : ((p.tile hd hf aa bb cc).run.P.work:ℝ) ≤ 2^x) :
    Under x (p.tile hd hf aa bb cc).args := by
  have t := Under.dims (p:=p.tile hd hf aa bb cc) hi hj hk cost
  have l := Under.dims (p:=p) hd he hf before
  have r : Under x [a,b,c] := by
    apply Under.split (Nat.pos_of_mul_pos_right (hi.trans_le aa))
      (Nat.pos_of_mul_pos_right (hj.trans_le bb)) (Nat.pos_of_mul_pos_right (hk.trans_le cc))
    rw [Script.tile_work] at cost
    exact le_trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ (by positivity))) cost
  rw [Script.args]
  exact (t.append (r.append l)).append args

theorem Under.batch {p : Script C ad a b c} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (u : Itinerary s C B n d) (h : ad u) (hn : 513 ≤ n) (hd : Φ n ≤ d)
    (old : (p.run.P.work:ℝ) ≤ 2^x) (args : Under x p.args)
    (amount : (fuel C n d:ℝ) ≤ 2^x) (cap : (↑(2^(n*d):ℕ):ℝ) ≤ 2^x) :
    Under x (p.batch ha hb hc u h hn hd).args := by
  have eq := Under.dims (p:=p) ha hb hc old
  have size : (resources C n d:ℝ) ≤ 2^x :=
    (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _
      (show 0 < expense d ^ 20 by unfold expense;positivity))).trans amount
  have aux (i : ℕ) (small : i ≤ resources C n d) : (i:ℝ) ≤ 2^x :=
    (Nat.cast_le.mpr small).trans size
  obtain ⟨l,r,_⟩ := Engine.sizes u hn hd
  have g := u.num_pos
  have gx := u.width_pos .x
  have gy := u.width_pos .y
  have gz := u.width_pos .z
  have q : u.width .y * u.width .z ≤ resources C n d :=
    (Nat.le_mul_of_pos_left _ g).trans l
  have yx : 0 < d := lt_of_lt_of_le (show 0 < Φ n by
    obtain ⟨e,_,_⟩ := BudgetTransfer.phi_bounds hn
    exact e) hd
  have eqn : Under x [n,d] := by
    intro v hv
    refine le_trans ?_ cap
    apply Nat.cast_le.mpr
    refine le_trans ?_ (Nat.lt_two_pow_self (n:=n*d)).le
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl
    · exact Nat.le_mul_of_pos_right _ yx
    · exact Nat.le_mul_of_pos_left _ (by omega)
  rw [Script.args]
  refine Under.append (eqn.append (eq.append (r:=[u.num,u.width .y,u.width .z,u.width .x,2^(n*d)]) ?_)) args
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact aux _ ((Nat.le_mul_of_pos_right _ (by positivity)).trans l)
  · exact aux _ ((Nat.le_mul_of_pos_right _ gz).trans q)
  · exact aux _ ((Nat.le_mul_of_pos_left _ gy).trans q)
  · exact aux _ ((Nat.le_mul_of_pos_left _ gz).trans ((Nat.le_mul_of_pos_left _ g).trans r))
  exact cap

end ThinMatmul.Aspect.Mesh
