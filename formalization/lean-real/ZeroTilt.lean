import SharpGains
import ThinMatmul.SingleRunThree

/-!
# The exact binomial factor at zero tilt

For exchange probability 1/D, the prescribed count is a mode.
The ties when D divides s+1 cause no loss. The two moves have the
same cancellation, but the first only earns a length change on
ordinary roots. The estimate includes the empty batch.
-/
namespace ThinMatmul.ZeroTilt
open PackedHistory (Batch bin)
open ThinMatmul.Dyadic (Pair frac)
open SingleRun (Trace)
open RealScores (logarithm)
open Population (ell r)
noncomputable section
variable {s D j n : ℕ} {q : Pair}

theorem bin_eq (s k : ℕ) : bin s k = s.choose k := by
  induction s generalizing k with
  | zero => cases k <;> simp [bin]
  | succ s ih =>
    cases k with
    | zero => simp [bin]
    | succ k => rw [bin,Nat.choose_succ_succ,ih,ih]

def term (s D j : ℕ) := s.choose j * (D-1)^(s-j)

private theorem ratio (hj : j < s) (D : ℕ) :
    term s D (j+1)*((j+1)*(D-1)) = term s D j * (s-j) := by
  unfold term
  rw [show s-j = s-(j+1)+1 by omega,pow_succ]
  rw [show s-(j+1)+1 = s-j by omega]
  calc
    _ = (s.choose (j+1)*(j+1))*((D-1)^(s-(j+1))*(D-1)) := by ac_rfl
    _ = _ := by rw [Nat.choose_succ_right_eq]; ac_rfl

theorem mode (hD : 2 ≤ D) (hj : j ≤ s) : term s D j ≤ term s D (s/D) := by
  have pos (j : ℕ) : 0 < (j+1)*(D-1) := Nat.mul_pos (Nat.succ_pos _) (by omega)
  rcases le_total j (s/D) with left|right
  · clear hj
    induction left using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ i hi ih =>
      have ij : (i+1)*D ≤ s := (Nat.le_div_iff_mul_le (by omega : 0 < D)).mp hi
      have e : (i+1)*2 ≤ (i+1)*D := Nat.mul_le_mul_left _ hD
      have near : (i+1)*(D-1) ≤ s-i := by rw [Nat.mul_sub,Nat.mul_one]; omega
      refine le_trans ?_ ih
      apply Nat.le_of_mul_le_mul_right _ (pos i)
      rw [ratio (by omega : i < s)]
      exact Nat.mul_le_mul_left _ near
  · induction j, right using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih =>
      have ij := (Nat.lt_mul_div_succ s (by omega : 0 < D)).trans_le
        (Nat.mul_le_mul_left D (Nat.succ_le_succ hi))
      rw [Nat.mul_comm D] at ij
      change s < (i+1)*D at ij
      have near : s-i ≤ (i+1)*(D-1) := by rw [Nat.mul_sub,Nat.mul_one]; omega
      refine le_trans ?_ (ih (by omega))
      apply Nat.le_of_mul_le_mul_right _ (pos i)
      rw [ratio (by omega : i < s)]
      exact Nat.mul_le_mul_left _ near

theorem total (s : ℕ) (hD : 2 ≤ D) :
    ∑ j ∈ Finset.range (s+1), term s D j = D^s := by
  have eq : 1+(D-1) = D := by omega
  simpa only [eq,one_pow,one_mul,Nat.cast_id,term,mul_comm] using (add_pow 1 (D-1) s).symm

theorem mode_bounds (s : ℕ) (hD : 2 ≤ D) :
    term s D (s/D) ≤ D^s ∧ D^s ≤ (s+1)*term s D (s/D) := by
  rw [← total s hD]
  constructor
  · apply Finset.single_le_sum (f := fun j => term s D j) (fun _ _ => Nat.zero_le _)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_self ..))
  · refine (Finset.sum_le_sum (fun j hj => mode hD
      (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))).trans ?_
    simp

def denominator (q : Pair) (second : Bool) := if second then 2*q.u else 2*q.u-1

def spend (q : Pair) (second : Bool) := if second then 2*q.u-2 else 2*q.u-1

def retained (b : Batch) (second : Bool) := if second then b.s else b.s-b.k

def count (j : Fin 3) (i : Bool) (bs : List Batch) : ℕ :=
  (bs.map fun b => if b.held = j then 0 else retained b i).sum

def heldCount (j : Fin 3) (i : Bool) (bs : List Batch) : ℕ :=
  (bs.map fun b => if b.held = j then retained b i else 0).sum

def mass (b : Batch) (D : ℕ) :=
  (b.M : ℝ)*((D-1:ℕ):ℝ)^(b.s-b.k)/(D:ℝ)^b.s

def factor (b : Batch) (p : ℕ) :=
  (b.M : ℝ)*((p+1:ℕ):ℝ)^(b.s-b.k)/(p:ℝ)^b.s

def shrink (q : Pair) := (q.u:ℝ)/((q.u:ℝ)-1)

theorem rounded (a : Trace s n 0) (hn : 0 < n) (hq : q.Valid)
    (i : Bool) (b : Batch) (hb : b ∈ a.plan q i) :
    b.k = b.s / denominator q i := by
  rw [a.data.rounded q hq i b hb]
  have hu := hq.1
  have u : 2*n*q.u = (2*q.u)*n := by ring
  cases i
  · simp only [Bool.false_eq_true,ite_false,denominator,Nat.mul_zero,Nat.add_zero,
      show 2*n-n=n by omega,u,← Nat.sub_one_mul]
    exact Nat.mul_div_mul_right _ _ hn
  · simp only [ite_true,denominator,Nat.mul_zero,Nat.add_zero,u]
    exact Nat.mul_div_mul_right _ _ hn

theorem probability (b : Batch) (hD : 2 ≤ D) :
    mass b D = b.M*(1/(D:ℝ))^b.k * (1-1/(D:ℝ))^(b.s-b.k) := by
  have pos : (0:ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have h : 1-1/(D:ℝ) = ((D-1:ℕ):ℝ)/D := by
    rw [Nat.cast_sub (by omega : 1 ≤ D),Nat.cast_one]
    field_simp
  unfold mass
  rw [h,div_pow,div_pow,one_pow,← mul_div_assoc (b.M:ℝ) 1,div_mul_div_comm,← pow_add,
    Nat.add_sub_of_le b.fit,mul_one]

theorem mass_bounds (b : Batch) (hD : 2 ≤ D) (h : b.k = b.s / D) :
    1/((b.s:ℝ)+1) ≤ mass b D ∧ mass b D ≤ 1 := by
  have pos : 0 < (D:ℝ)^b.s := by exact_mod_cast Nat.pow_pos (n := b.s) (by omega : 0 < D)
  have e : mass b D = (term b.s D (b.s/D):ℝ)/(D:ℝ)^b.s := by
    unfold mass Batch.M term
    rw [h,bin_eq,Nat.cast_mul,Nat.cast_pow]
  rw [e]
  obtain ⟨hi,lo⟩ := mode_bounds b.s hD
  constructor
  · rw [div_le_div_iff₀ (by positivity) pos,one_mul,mul_comm]
    exact_mod_cast lo
  · rw [div_le_iff₀ pos,one_mul]
    exact_mod_cast hi

theorem cancellation (hq : q.Valid) (i : Bool) (b : Batch) :
    factor b (spend q i) = mass b (denominator q i) * shrink q ^ retained b i := by
  have hu := hq.1
  have pos : 1 < (q.u:ℝ) := by exact_mod_cast hu
  have nonzero : shrink q ≠ 0 := (div_pos (by linarith) (by linarith) :
    (0:ℝ) < (q.u:ℝ)/((q.u:ℝ)-1)).ne'
  cases i
  · have ordinary : ((2*q.u-1+1:ℕ):ℝ) = ((2*q.u-1-1:ℕ):ℝ) * shrink q := by
      unfold shrink
      rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*q.u),Nat.sub_sub,
        Nat.cast_sub (by omega : 1+1 ≤ 2*q.u)]
      push_cast
      field_simp [(sub_pos.mpr pos).ne']
    simp only [factor,spend,mass,denominator,retained,Bool.false_eq_true,ite_false,ordinary,mul_pow]
    ring
  · have both : ((2*q.u:ℕ):ℝ) = ((2*q.u-2:ℕ):ℝ) * shrink q := by
      unfold shrink
      rw [Nat.cast_sub (by omega : 2 ≤ 2*q.u)]
      push_cast
      field_simp [(sub_pos.mpr pos).ne']
    simp only [factor,spend,mass,denominator,retained,ite_true,
      show 2*q.u-2+1 = 2*q.u-1 by omega]
    rw [both,mul_pow,← div_div,div_mul_cancel₀ _ (pow_ne_zero _ nonzero)]

theorem length_change (hq : q.Valid) :
    Real.log (shrink q) = Gains.step logarithm (frac ℝ q) := by
  have pos : 1 < (q.u:ℝ) := by exact_mod_cast hq.1
  have eq : shrink q = (1-1/(q.u:ℝ))⁻¹ := by
    unfold shrink
    rw [← one_div (1-1/(q.u:ℝ))]
    field_simp [(sub_pos.mpr pos).ne']
  rw [eq,Real.log_inv]
  rfl

/-- The entire loss against the actual length changes is the
probability of the modal exchange count, counted with its multiplicity. -/
theorem batch (a : Trace s n 0) (hn : 0 < n) (hq : q.Valid)
    (i : Bool) (b : Batch) (hb : b ∈ a.plan q i) :
    let m := mass b (denominator q i)
    let g := factor b (spend q i)
    let L := (retained b i:ℝ)*Gains.step logarithm (frac ℝ q)
    (1/((b.s:ℝ)+1) ≤ m ∧ m ≤ 1) ∧
    0 < g ∧ Real.log g - L = Real.log m ∧
    -Real.log ((b.s:ℝ)+1) ≤ Real.log g - L ∧ Real.log g - L ≤ 0 := by
  intro m g L
  have hu := hq.1
  have D : 2 ≤ denominator q i := by cases i <;> simp [denominator] <;> omega
  have small := mass_bounds b D (rounded a hn hq i b hb)
  have mp : 0 < m := lt_of_lt_of_le (by positivity) small.1
  have up : 1 < (q.u:ℝ) := by exact_mod_cast hu
  have sp : 0 < shrink q := div_pos (by linarith) (sub_pos.mpr up)
  have eq : g = m*shrink q ^ retained b i := cancellation hq i b
  have logeq : Real.log g - L = Real.log m := by
    rw [eq,Real.log_mul mp.ne' (pow_pos sp _).ne',Real.log_pow,length_change hq]
    exact add_sub_cancel_right _ _
  refine ⟨small,eq.symm ▸ mul_pos mp (pow_pos sp _),logeq,?_⟩
  rw [logeq]
  exact ⟨by simpa using Real.log_le_log (by positivity) small.1,Real.log_nonpos mp.le small.2⟩

theorem exponential (hq : q.Valid) (i : Bool) (b : Batch) :
    factor b (spend q i) = mass b (denominator q i) *
      Real.exp ((retained b i:ℝ)*Gains.step logarithm (frac ℝ q)) := by
  have up : 1 < (q.u:ℝ) := by exact_mod_cast hq.1
  have sp : 0 < shrink q := div_pos (by linarith) (sub_pos.mpr up)
  rw [Real.exp_nat_mul,← length_change hq,Real.exp_log sp,cancellation hq]

/-- The batches holding a leg contribute no reading cost on that leg. -/
def lost (j : Fin 3) (q : Pair) (i : Bool) (b : Batch) :=
  if b.held = j then 0 else
    (retained b i:ℝ)*Gains.step logarithm (frac ℝ q) - Real.log (factor b (spend q i))

def move (j : Fin 3) (a : Trace s n 0) (q : Pair) (i : Bool) := ((a.plan q i).map (lost j q i)).sum

def loss (j : Fin 3) (a : Trace s n 0) :=
  ((Dyadic.schedule (Dyadic.level n) n).map (fun q => move j a q false + move j a q true)).sum

private theorem list_bound {α : Type} (l : List α) (f : α → ℝ) (v : ℝ)
    (h : ∀ j ∈ l, 0 ≤ f j ∧ f j ≤ v) :
    0 ≤ (l.map f).sum ∧ (l.map f).sum ≤ l.length*v := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨lo,hi⟩ := h a List.mem_cons_self
    obtain ⟨u,w⟩ := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    exact ⟨add_nonneg lo u, by linarith⟩

theorem move_bound (j : Fin 3) (a : Trace s n 0) (hn : 0 < n) (hq : q.Valid) (i : Bool) :
    0 ≤ move j a q i ∧ move j a q i ≤ 3*Real.log ((s:ℝ)+1) := by
  have pos : 0 ≤ Real.log ((s:ℝ)+1) := Real.log_nonneg (by simp)
  have h (b : Batch) (hb : b ∈ a.plan q i) :
      0 ≤ lost j q i b ∧ lost j q i b ≤ Real.log ((s:ℝ)+1) := by
    obtain ⟨_,_,_,lo,hi⟩ := batch a hn hq i b hb
    have small : (b.s:ℝ)+1 ≤ (s:ℝ)+1 := by
      exact_mod_cast Nat.add_le_add_right (SingleRun.active_bound (a.data.policy q i) b hb) 1
    have bound := Real.log_le_log (by positivity) small
    unfold lost
    split
    · exact ⟨le_rfl,pos⟩
    · exact ⟨sub_nonneg.mpr (sub_nonpos.mp hi),by linarith⟩
  obtain ⟨lo,hi⟩ := list_bound _ _ _ h
  exact ⟨lo,hi.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast a.few q hq i) pos)⟩

theorem trace_bound (j : Fin 3) (a : Trace s n 0) (hn : 0 < n) :
    0 ≤ loss j a ∧ loss j a ≤ n*(r n:ℝ)*(6*Real.log ((s:ℝ)+1)) := by
  have h (q : Pair) (hq : q ∈ Dyadic.schedule (Dyadic.level n) n) :
      0 ≤ move j a q false + move j a q true ∧
      move j a q false + move j a q true ≤ 6*Real.log ((s:ℝ)+1) := by
    have hv := (Dyadic.path (Dyadic.level n) n).valid q hq
    obtain ⟨p,q₁⟩ := move_bound j a hn hv false
    obtain ⟨r,q₂⟩ := move_bound j a hn hv true
    exact ⟨add_nonneg p r,by linarith⟩
  obtain ⟨lo,hi⟩ := list_bound _ _ _ h
  have pos : 0 ≤ Real.log ((s:ℝ)+1) := Real.log_nonneg (by simp)
  have count : (Dyadic.schedule (Dyadic.level n) n).length ≤ n*r n := Dyadic.steps _ _
  exact ⟨lo,hi.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast count) (by positivity))⟩

private theorem short (j : Fin 3) (a : Trace s n 0) (hn : 0 < n) (hs : s ≤ 2*n^5) :
    0 ≤ loss j a ∧ loss j a ≤ 42*((n:ℝ)*r n*ell n)*Real.log 2 := by
  have h : s+1 ≤ 2^(7*ell n) := calc
    s+1 ≤ n^5*4 := by have := Nat.pow_pos (n:=5) hn; omega
    _ ≤ (2^ell n)^5 * 2^2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Population.ell_lower n) _)
    _ ≤ _ := by
      rw [← Nat.pow_mul, ← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by have := Population.ell_pos n; omega)
  have e := Real.log_le_log (by positivity : (0:ℝ) < s+1)
    (show (s:ℝ)+1 ≤ 2^(7*ell n) by exact_mod_cast h)
  rw [Real.log_pow] at e
  push_cast at e
  obtain ⟨lo,hi⟩ := trace_bound j a hn
  refine ⟨lo,hi.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 6))
    (by positivity : (0:ℝ) ≤ n*(r n:ℝ))).trans_eq (by ring)

/-- The entire binomial loss on a fixed leg from all three runs is at most 126d bits. -/
theorem three (j : Fin 3) {d : ℕ} (a : SingleRun.Three n d 0) (hn : 257 ≤ n)
    (hd : n*r n*ell n ≤ d) (hu : d ≤ n^5) :
    0 ≤ loss j a.a + loss j a.b + loss j a.c ∧
    loss j a.a + loss j a.b + loss j a.c ≤ 126*(d:ℝ)*Real.log 2 := by
  have bound : n ≤ d := Nat.le_trans (Nat.le_mul_of_pos_right _ (Population.mesh_size hn).1)
    (Nat.le_trans (Nat.le_mul_of_pos_right _ (Population.ell_pos _)) hd)
  have eq := (SingleRun.partition (by omega) bound).total
  obtain ⟨px,x⟩ := short j a.a (by omega) (by omega)
  obtain ⟨py,y⟩ := short j a.b (by omega) (by omega)
  obtain ⟨pz,z⟩ := short j a.c (by omega) (by omega)
  have h := mul_le_mul_of_nonneg_right
    (show (n:ℝ)*r n*ell n ≤ d by exact_mod_cast hd) (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  exact ⟨add_nonneg (add_nonneg px py) pz,by linarith⟩

def earned (j : Fin 3) (q : Pair) (i : Bool) (b : Batch) :=
  if b.held = j then 0 else Real.log (factor b (spend q i))

theorem move_eq (j : Fin 3) (a : Trace s n 0) (q : Pair) (i : Bool) :
    ((a.plan q i).map (earned j q i)).sum + move j a q i =
      (count j i (a.plan q i):ℝ)*Gains.step logarithm (frac ℝ q) := by
  unfold move count
  generalize a.plan q i = bs
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,add_mul]
    rw [add_add_add_comm,ih]
    simp only [earned,lost]
    split <;> simp

def gain (j : Fin 3) (a : Trace s n 0) :=
  ((Dyadic.schedule (Dyadic.level n) n).map fun q =>
    ((a.plan q false).map (earned j q false)).sum +
    ((a.plan q true).map (earned j q true)).sum).sum

theorem gain_eq (j : Fin 3) (a : Trace s n 0) :
    gain j a + loss j a =
      ((Dyadic.schedule (Dyadic.level n) n).map fun q =>
        ((count j false (a.plan q false) + count j true (a.plan q true) : ℕ):ℝ)*
          Gains.step logarithm (frac ℝ q)).sum := by
  unfold gain loss
  generalize Dyadic.schedule (Dyadic.level n) n = ps
  induction ps with
  | nil => simp
  | cons q ps ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [add_add_add_comm,ih,add_add_add_comm,move_eq,move_eq,Nat.cast_add,add_mul]

open RunClock (Config Counts State Rule)
open PackedHistory (History)
variable {c : Counts}

/-- Every root is counted exactly once on X in a pair. The first
move counts the roots with unchanged output other than X. The
second move supplies the old X outputs and both exchange sets. -/
theorem count_total (a : Config) (ps : List Pair) (w : State s c)
    (v : History (a.batches ps c)) (q : Pair) (hq : q ∈ ps) :
    count 0 false (a.logs ps w v q false).batches +
      count 0 true (a.logs ps w v q true).batches = s := by
  induction ps generalizing c with
  | nil => contradiction
  | cons p ps ih =>
    obtain ⟨i,j,r,t,v⟩ := v
    by_cases he : q = p
    · subst p
      let f := a.rule q false
      let g := a.rule q true
      let d := c.side (a.chooseZ q)
      let e := (f.step d).turn
      have eq := (w.side (a.chooseZ q)).perm.length_eq
      rw [List.length_append,List.length_append,(w.side _).lx,(w.side _).ly,(w.side _).lz,
        List.length_finRange] at eq
      change d.x + (d.y + d.z) = s at eq
      have left : count 0 false [f.Y d, f.Z d] = d.y-f.number d.y + (d.z-f.number d.z) := by
        unfold count
        cases side : a.chooseZ q <;> simp [Rule.Y,Rule.Z,retained,f,Config.rule,side]
      have right : count 0 true [g.Y e, g.Z e] = e.y := by
        unfold count
        cases side : a.chooseZ q <;> simp [Rule.Y,Rule.Z,retained,g,Config.rule,side]
      simp only [Config.logs,ite_true,Bool.false_eq_true,ite_false,RunClock.record]
      rw [left,right]
      change _ + (d.x+(f.number d.y+f.number d.z)) = s
      have := f.fit d.y
      have := f.fit d.z
      omega
    · simp only [Config.logs,he,ite_false]
      exact ih _ v (List.mem_cons.mp hq |>.resolve_left he)

abbrev config (n : ℕ) (z : Pair → Bool) : Config := ⟨n,0,z⟩

theorem ranked (z : Pair → Bool) (hn : 257 ≤ n) (v : History ((config n z).run s)) :
    let a := (config n z).runTrace hn (by simp) s v
    gain 0 a + loss 0 a = s*((n:ℝ)*Real.log 2) := by
  intro a
  rw [gain_eq]
  have h (q : Pair) (hq : q ∈ Dyadic.schedule (Dyadic.level n) n) :
      count 0 false (a.plan q false) + count 0 true (a.plan q true) = s :=
    count_total (config n z) _ (RunClock.start s) v q
      (by rw [Config.route,SharpGains.itinerary_eq]; exact List.mem_reverse.mpr hq)
  have eq : (n:ℝ)*Real.log 2 = Gains.duration logarithm
      (Dyadic.times ℝ (Dyadic.schedule (Dyadic.level n) n)) :=
    (Dyadic.exact_duration logarithm _ _).symm
  rw [eq,Gains.duration,Dyadic.times,List.map_map]
  clear eq
  generalize Dyadic.schedule (Dyadic.level n) n = ps at *
  induction ps with
  | nil => simp
  | cons q ps ih =>
    simp only [List.map_cons,List.sum_cons,mul_add,h q List.mem_cons_self]
    rw [ih (fun p hp => h p (List.mem_cons_of_mem q hp))]
    rfl

end
end ThinMatmul.ZeroTilt
