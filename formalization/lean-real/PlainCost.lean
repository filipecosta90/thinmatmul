import PlainLimits

/-!
# Addition counts after projection and merging

The size of the simultaneous algebra and the number of prime choices
are bounded in terms of Φ alone. First-network charges therefore use
Φ, while the vector maps, their coefficient lengths and the Bézout
scalars may use the larger parameter q.
-/
namespace ThinMatmul.BudgetTransfer
open ShortListScale IntegralList GroupedCopies GroupedRect.Combine
open IntegerGates SmoothOrders IntegralPlain
open Population (ell)
noncomputable section
variable {n q I x y k : ℕ} {A : ℝ}

local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))

private def overhead (A : ℝ) (s : ℕ) := factor A s ^ 2 * factor 2456 s ^ 5

private theorem absorb_overhead {s : ℕ} (hs : 0 < s) :
    16384 * overhead A s ≤ factor (2*A+20000) s := by
  have num : (16384:ℝ) ≤ factor 14 s := by
    have h := absorb 14 hs
    norm_num at h
    exact h
  have pw (c : ℝ) (j : ℕ) : (factor c s)^j = factor (j*c) s := by
    rw [factor,factor,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    ring
  rw [overhead,pw,pw,← add]
  apply (mul_le_mul_of_nonneg_right num nonneg).trans
  rw [← add]
  apply raise_cost _ _
  push_cast
  linarith

/-- Common upper bounds on the prime count, the dimension, and the two
integer bit parameters. -/
private theorem parameters_bound {s : ℕ} (hn : 513 ≤ n) (hs : Φ n ≤ s) :
    ((choices n).card:ℝ) ≤ factor 2456 s ∧ (dim n:ℝ) ≤ factor 2456 s ∧
    (commonBits n:ℝ) ≤ factor 2456 s ∧ (ell n:ℝ) ≤ factor 2456 s := by
  have lift := grow (by norm_num : (0:ℝ) ≤ 2456) hs
  have dims : (dim n:ℝ) ≤ factor 2456 s := (dimensions hn le_rfl).trans lift
  have cb : commonBits n ≤ dim n := Nat.lt_two_pow_self.le
  have bits : ell n ≤ commonBits n := by
    rw [commonBits]
    exact (Nat.le_self_pow (by decide : 2 ≠ 0) (ell n)).trans
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (by omega)))
  refine ⟨(choice_count hn).trans ((raise_cost (by norm_num) _).trans lift),dims,?_,?_⟩
  · exact (Nat.cast_le.mpr cb).trans dims
  · exact (Nat.cast_le.mpr (bits.trans cb)).trans dims

private theorem absorb_rows {c d u r : ℕ} {X : ℝ} (hs : 0 < n)
    (ha : 0 ≤ A) (hc : (c:ℝ) ≤ factor 2456 n) (hd : (d:ℝ) ≤ factor 2456 n)
    (hu : (u:ℝ) ≤ X * factor A n) (hr : r ≤ c*(u*(d*d))) :
    (r:ℝ) ≤ X * factor (2*A+20000) n := by
  let f := factor A n
  let z := factor 2456 n
  have f1 : 1 ≤ f := one ha _
  have z1 : 1 ≤ z := one (by norm_num) _
  have fp : 0 < f := by linarith
  have zp : 0 < z := by linarith
  have xp : 0 ≤ X := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans hu) fp
  have h := Nat.cast_le (α := ℝ) |>.mpr hr
  push_cast at h
  calc
    _ ≤ z * (X*f * (z*z)) := h.trans (by gcongr)
    _ = X*(f*z^3) := by ring
    _ ≤ X*(16384*overhead A n) := by
      have a : f ≤ f^2 := by nlinarith
      have b : z^3 ≤ z^5 := pow_le_pow_right₀ z1 (by decide)
      apply mul_le_mul_of_nonneg_left _ xp
      exact (mul_le_mul a b (by positivity) (by positivity)).trans
        (le_mul_of_one_le_left (by positivity) (by norm_num))
    _ ≤ _ := mul_le_mul_of_nonneg_left (absorb_overhead hs) xp


/-- A uniform estimate for each of the three projected networks. -/
private theorem network {c u b h r : ℕ} {X : ℝ} (ha : 0 ≤ A) (xp : 0 ≤ X)
    (count : (c:ℝ) ≤ factor 2456 n)
    (bits : (b:ℝ) ≤ 30 * (factor A n * factor 2456 n))
    (charge : (u:ℝ) ≤ 60 * (X*factor A n) * (factor 2456 n)^3)
    (copy : (h:ℝ) ≤ 4*X)
    (bill : r ≤ (2*b+2) * (c*u+(c+1)*h)) :
    (r:ℝ) ≤ 8192 * (X*overhead A n) := by
  let f := factor A n
  let z := factor 2456 n
  have f1 : 1 ≤ f := one ha _
  have z1 : 1 ≤ z := one (by norm_num) _
  have fp : 0 ≤ f := by linarith
  have zp : 0 ≤ z := by linarith
  have mult : 1 ≤ f*z := one_le_mul_of_one_le_of_one_le f1 z1
  have mult' : X ≤ X*f*z^3 := (le_mul_of_one_le_right xp f1).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ z1))
  have bit : 2*(b:ℝ)+2 ≤ 62*(f*z) := by linarith only [bits,mult]
  have succ : (c:ℝ)+1 ≤ 2*z := by linarith only [count,z1]
  have aux : (h:ℝ) ≤ 4*(X*f*z^3) := by linarith only [copy,mult']
  have h := Nat.cast_le (α := ℝ) |>.mpr bill
  push_cast at h
  calc
    _ ≤ (62*(f*z))*(z*(60*(X*f)*z^3)+(2*z)*(4*(X*f*z^3))) :=
      h.trans (by gcongr)
    _ = 4216*(X*(f^2*z^5)) := by ring
    _ ≤ 8192*(X*(f^2*z^5)) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

private theorem linear_network {c d u b h r : ℕ} {X : ℝ} (ha : 0 ≤ A) (xp : 0 ≤ X)
    (count : (c:ℝ) ≤ factor 2456 n) (size : (d:ℝ) ≤ factor 2456 n)
    (bits : (b:ℝ) ≤ factor A n)
    (charge : (u:ℝ) ≤ X*factor A n)
    (copy : (h:ℝ) ≤ X)
    (bill : r ≤ (2*(b+d)+2) * (c*(u*(10*d^2))+(c+1)*h)) :
    (r:ℝ) ≤ 8192 * (X*overhead A n) := by
  let f := factor A n
  let z := factor 2456 n
  have f1 : 1 ≤ f := one ha _
  have z1 : 1 ≤ z := one (by norm_num) _
  have fp : 0 ≤ f := by linarith
  have zp : 0 ≤ z := by linarith
  apply network ha xp count _ _ _ bill
  · rw [Nat.cast_add]
    linarith only [bits,size,le_mul_of_one_le_right fp z1,le_mul_of_one_le_left zp f1]
  · push_cast
    calc
      _ ≤ X*f*(60*z^3) := by
        have ht : (d:ℝ)^2 ≤ z^3 := (pow_le_pow_left₀ (Nat.cast_nonneg _) size 2).trans
          (pow_le_pow_right₀ z1 (by decide))
        exact mul_le_mul charge (mul_le_mul (by norm_num) ht (by positivity) (by positivity))
          (by positivity) (by positivity)
      _ = _ := by unfold f z; ring
  · linarith

private theorem decode_bits {b d w e : ℕ} (ha : 0 ≤ A)
    (bits : (b:ℝ) ≤ factor A n) (size : (d:ℝ) ≤ factor 2456 n)
    (width : (w:ℝ) ≤ factor 2456 n) (small : (e:ℝ) ≤ factor 2456 n) :
    ((max (b+d) (28*e+2*(w*b)) : ℕ):ℝ) ≤ 30*(factor A n*factor 2456 n) := by
  have fp := nonneg (A := A) (n := n)
  have zp := nonneg (A := 2456) (n := n)
  have f := le_mul_of_one_le_right fp (one (by norm_num : (0:ℝ) ≤ 2456) n)
  have z := le_mul_of_one_le_left zp (one ha n)
  have p := mul_le_mul width bits (Nat.cast_nonneg _) zp
  rw [Nat.cast_max]
  push_cast
  exact max_le (by linarith only [bits,size,f,z]) (by linarith only [small,p,z])

private theorem decoder {c d u b h r : ℕ} {X : ℝ} (ha : 0 ≤ A) (xp : 0 ≤ X)
    (count : (c:ℝ) ≤ factor 2456 n) (size : (d:ℝ) ≤ factor 2456 n)
    (bits : (b:ℝ) ≤ 30 * (factor A n * factor 2456 n))
    (charge : (u:ℝ) ≤ X*factor A n)
    (copy : (h:ℝ) ≤ X)
    (bill : r ≤ (2*b+2)*(c*((u+u+h)*(20*d^3))+c*(4*h))) :
    (r:ℝ) ≤ 8192 * (X*overhead A n) := by
  have r' : r ≤ (2*b+2)*(c*((u+u+h)*(20*d^3))+(c+1)*(4*h)) :=
    bill.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (Nat.le_succ _)) _))
  apply network ha xp count bits _ _ r'
  · push_cast
    have up : (u:ℝ)+u+h ≤ 3*(X*factor A n) := by
      linarith only [charge,copy,le_mul_of_one_le_right xp (one ha n)]
    have fp := nonneg (A := A) (n := n)
    have zp := nonneg (A := 2456) (n := n)
    calc
      _ ≤ 3*(X*factor A n)*(20*(factor 2456 n)^3) := by gcongr
      _ = _ := by ring
  · push_cast
    linarith only [copy]


private theorem absorb_total {X Y : ℝ} (hn : 0 < n) (xp : 0 ≤ X)
    (h : Y ≤ 16384 * (X*overhead A n)) :
    Y ≤ X*factor (2*A+20000) n := by
  rw [mul_left_comm] at h
  exact h.trans (mul_le_mul_of_nonneg_left (absorb_overhead hn) xp)

/-- The extra dictionary rows and first-map time can have different
multipliers. Neither scales the bit bound on a single gate. -/
def weightedLimits (n q I x y : ℕ) (A S F : ℝ) : Budget :=
  { limits n q I x y A with
    extra := ⌊area I x y * factor A (Φ n) * S⌋₊
    first := fun u v => ⌊(u:ℝ)*v*area I x y*F*factor A (Φ n)⌋₊ }

structure WeightedCosts (n q : ℕ) (A S F : ℝ) {r e : ℕ}
    (P : ListForm ℤ (Target I x y k) r e) : Prop where
  terms : (r:ℝ) ≤ area I x y * factor A q
  extra : (e:ℝ) ≤ area I x y * factor A (Φ n) * S
  networks : ∀ u v : ℕ, q ≤ u*v → ∃ G : Batch P u v,
    Plain G.first.gates ∧ Plain G.right.gates ∧ Plain G.decode.gates ∧
    (G.first.cost:ℝ) ≤ (u:ℝ)*v*area I x y*F*factor A (Φ n) ∧
    (G.right.cost:ℝ)+G.decode.cost ≤ area I x y*factor A q

theorem weighted_network {S F : ℝ} (fp : 1 ≤ F) (hn : 513 ≤ n) (hq : Φ n ≤ q)
    (ha : 0 ≤ A) (fit : k ≤ min x y) (u v first right decode : ℕ)
    (bill : let B := weightedLimits n q I x y A S F
            first ≤ (2*(B.leftBits+dim n)+2) *
              ((choices n).card * firstCost n B u v + ((choices n).card+1)*(u*v*(I*(x*y)))) ∧
            right ≤ (2*(B.rightBits+dim n)+2) *
              ((choices n).card * rightCost n B + ((choices n).card+1)*(I*(y*k))) ∧
            decode ≤ (2*decodeBits n B+2) *
              ((choices n).card * decodeCost n B I x k + (choices n).card*(4*(I*(x*k)))) ) :
    (first:ℝ) ≤ (u:ℝ)*v*area I x y*F*factor (2*A+20000) (Φ n) ∧
      (right:ℝ)+decode ≤ area I x y*factor (2*A+20000) q := by
  let L := weightedLimits n q I x y A S F
  have a := area_pos (I := I) (x := x) (y := y)
  have φ := (phi_bounds hn).1
  have pos := φ.trans_le hq
  have f := nonneg (A := A) (n := q)
  have g := nonneg (A := A) (n := Φ n)
  have width : (L.products:ℝ) ≤ area I x y * factor A q := Nat.floor_le (mul_nonneg a f)
  obtain ⟨choices₁,dim₁,_,_⟩ := parameters_bound hn (le_refl (Φ n))
  obtain ⟨choices₂,dim₂,w,e⟩ := parameters_bound hn hq
  obtain ⟨h₁,h₂,h₃⟩ := bill
  constructor
  · have ba : 0 ≤ (u:ℝ)*v*area I x y := by positivity
    have batch := mul_nonneg ba (zero_le_one.trans fp)
    have inputs : ((u*v*(I*(x*y)):ℕ):ℝ) ≤ (u:ℝ)*v*area I x y*F := by
      apply le_trans _ (le_mul_of_one_le_right ba fp)
      simp only [Nat.cast_mul,area,le_refl]
    have bill : (L.first u v:ℝ) ≤ (u:ℝ)*v*area I x y*F*factor A (Φ n) :=
      Nat.floor_le (mul_nonneg batch g)
    have bits : (L.leftBits:ℝ) ≤ factor A (Φ n) := Nat.floor_le g
    have first := linear_network ha batch choices₁ dim₁ bits bill inputs h₁
    exact absorb_total φ batch (first.trans (mul_le_mul_of_nonneg_right (by norm_num)
      (mul_nonneg batch (mul_nonneg (sq_nonneg _) (pow_nonneg nonneg _)))))
  · obtain ⟨hx,hy⟩ := le_min_iff.mp fit
    have ins : ((I*(y*k):ℕ):ℝ) ≤ area I x y := by
      rw [area,Nat.cast_mul,Nat.cast_mul,mul_comm (y:ℝ)]
      gcongr
    have outs : ((I*(x*k):ℕ):ℝ) ≤ area I x y := by
      rw [area,Nat.cast_mul,Nat.cast_mul]
      gcongr
    have bits : (L.rightBits:ℝ) ≤ factor A q := Nat.floor_le f
    have right := linear_network ha a choices₂ dim₂ bits width ins h₂
    have out := decoder ha a choices₂ dim₂ (decode_bits ha bits dim₂ w e) width outs h₃
    apply absorb_total pos a
    exact (add_le_add right out).trans_eq (by rw [← add_mul]; norm_num)

theorem weighted_cost {S F : ℝ} (sv : 0 ≤ S) (fp : 1 ≤ F) (hn : 513 ≤ n) (hq : Φ n ≤ q) (ha : 0 ≤ A) (fit : k ≤ min x y)
    {ps : List (Piece (Target I x y k))} (ok : Compiled n (weightedLimits n q I x y A S F) ps) :
    WeightedCosts n q (2*A+20000) S F (merge ps) := by
  let L := weightedLimits n q I x y A S F
  have a := area_pos (I := I) (x := x) (y := y)
  have φ := (phi_bounds hn).1
  have pos := φ.trans_le hq
  have f := nonneg (A := A) (n := q)
  have g := nonneg (A := A) (n := Φ n)
  have width : (L.products:ℝ) ≤ area I x y * factor A q := Nat.floor_le (mul_nonneg a f)
  have length : (L.extra:ℝ) ≤ (area I x y * S) * factor A (Φ n) := by
    rw [mul_right_comm]
    exact Nat.floor_le (mul_nonneg (mul_nonneg a g) sv)
  obtain ⟨choices₁,dim₁,_,_⟩ := parameters_bound hn (le_refl (Φ n))
  obtain ⟨choices₂,dim₂,_,_⟩ := parameters_bound hn hq
  refine ⟨absorb_rows pos ha choices₂ dim₂ width ok.terms,?_,?_⟩
  · rw [mul_right_comm]
    have lift : (ps.map Piece.extra).sum ≤ (choices n).card * (L.extra*(dim n*dim n)) := by
      have one_dim : 1 ≤ dim n := Nat.one_le_two_pow
      exact ok.extra.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.le_mul_of_pos_right _ one_dim)))
    exact absorb_rows φ ha choices₁ dim₁ length lift
  intro u v many
  obtain ⟨G,plain₁,plain₂,plain₃,h₁,h₂,h₃⟩ := ok.networks u v many
  exact ⟨G,plain₁,plain₂,plain₃,weighted_network (S:=S) fp hn hq ha fit u v _ _ _ ⟨h₁,h₂,h₃⟩⟩

theorem plain_cost (hn : 513 ≤ n) (hq : Φ n ≤ q) (ha : 0 ≤ A) (fit : k ≤ min x y)
    {ps : List (Piece (Target I x y k))} (ok : Compiled n (limits n q I x y A) ps) :
    PlainCosts n q (2*A+20000) (merge ps) := by
  have eq : weightedLimits n q I x y A (savingFactor n q) 1 = limits n q I x y A := by
    simp [weightedLimits,limits]
  rw [← eq] at ok
  have b := weighted_cost saving_pos le_rfl hn hq ha fit ok
  exact ⟨b.terms,b.extra,by simpa only [mul_one] using b.networks⟩

end
end ThinMatmul.BudgetTransfer
