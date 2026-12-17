import ZeroTilt
import ThinMatmul.SingleRunBits

/-!
# Exact gains of a held dot in a pooled group

The active histories may use arbitrary orders and places for skipped roots.
Their skipped digits contribute equally to input and output. Factoring out the
multiplicity leaves the same modal terms as in the estimates for a read.
-/
namespace ThinMatmul.ZeroTilt
open PackedHistory (Batch)
open SingleRun (Trace ranks)
open ThinMatmul.Dyadic (Pair frac level)
open RealScores (logarithm)
open Population (ell)
open Real (log)
noncomputable section
variable {μ : ℕ}
variable {s n : ℕ}

theorem ranks_pos (l : List Batch) : 0 < ranks l := by
  induction l with
  | nil => exact Nat.one_pos
  | cons b l ih => exact Nat.mul_pos (PackedHistory.bin_pos b.fit) ih

private theorem pool_counts {l : List Batch} {w : PackedPool.Choice} (h : PackedPool.Realized l w) :
    w.length = (l.map Batch.s).sum + w.count none ∧
    w.count (some false) = (l.map (fun b => b.s-b.k)).sum := by
  obtain ⟨R,d,P,x,t,g⟩ := h
  obtain ⟨len,num,skip⟩ := PackedPool.play_stats P x
  have add : (l.map (fun b => b.s-b.k)).sum + (l.map Batch.k).sum = (l.map Batch.s).sum := by
    clear P x g len num skip
    induction l with
    | nil => rfl
    | cons b l ih =>
      simp only [List.map_cons,List.sum_cons]
      have := b.fit
      omega
  rw [g.length_eq,g.count_eq,g.count_eq,List.length_append,List.length_replicate,
    List.count_append,List.count_append,len,skip]
  have h := PackedPool.count_choice (PackedPool.play P x)
  simp only [List.count_replicate,beq_self_eq_true,ite_true]
  simp
  omega

private theorem factors (l : List Batch) {p : ℕ} (hp : 0 < p) :
    (l.map (fun b => log (factor b p))).sum =
      log (ranks l:ℝ) + (((l.map (fun b => b.s-b.k)).sum:ℕ):ℝ) * log ((p+1:ℕ):ℝ)
      - ((l.map Batch.s).sum:ℝ) * log (p:ℝ) := by
  induction l with
  | nil => simp [ranks]
  | cons b l ih =>
    have h : 0 < b.M := PackedHistory.bin_pos b.fit
    have t := ranks_pos l
    simp only [List.map_cons,List.sum_cons,Nat.cast_add]
    rw [ih,show ranks (b::l) = b.M*ranks l by rfl,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
    rw [factor,Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity)
      (by positivity),Real.log_pow,Real.log_pow]
    simp only [Nat.cast_add]
    ring

theorem pool_eq {bs : List Batch} {w : PackedPool.Choice} {p : ℕ}
    (hp : 0 < p) (h : PackedPool.Realized bs w) :
    log (PackedPool.output (PackedPool.batch p w):ℝ) -
      log (PackedPool.input (PackedPool.batch p w):ℝ) + log (ranks bs:ℝ) =
      (bs.map (fun b => log (factor b p))).sum := by
  obtain ⟨len,ordinary⟩ := pool_counts h
  rw [factors bs hp,PackedPool.batch_input,PackedPool.batch_output,len,ordinary,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_pow,
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow,
    Nat.cast_add]
  simp only [Nat.cast_add]
  ring

open PackedHistory (Policy History)
open PackedPool (play Realized)

private def chosen (f : Batch → Bool) : {l : List Batch} →
    Policy (Fin s) l → History l → PackedPool.Choice
  | [],_,_ => []
  | b::_,(A,P),(i,x) =>
      let tail := chosen f (P (A.exchange i)) x
      if f b then PackedPool.marks A i ++ tail else tail

private theorem chosen_ok (f : Batch → Bool) {l : List Batch}
    (P : Policy (Fin s) l) (x : History l) :
    ∃ (Q : Policy (Fin s) (l.filter f)) (y : History (l.filter f)),
      play Q y = chosen f P x ∧ (play Q y).length ≤ (play P x).length := by
  induction l with
  | nil => exact ⟨(),(),rfl,le_rfl⟩
  | cons b l ih =>
    obtain ⟨A,P⟩ := P
    obtain ⟨i,x⟩ := x
    obtain ⟨Q,y,e,h⟩ := ih (P (A.exchange i)) x
    rw [chosen,play,List.length_append]
    by_cases hb : f b
    · rw [List.filter_cons_of_pos hb,ite_eq_left hb]
      exact ⟨(A,fun _ => Q),(i,y),by rw [play,e],by rw [play,List.length_append]; omega⟩
    · rw [List.filter_cons_of_neg hb,ite_eq_right hb]
      exact ⟨Q,y,e,by omega⟩

def moves (T : Trace s n μ) (j : Fin 3) : PackedPool.Moves := fun q i =>
  let u := chosen (fun b => decide (b.held = j)) (T.data.policy q i) (T.data.ranks q i)
  u ++ List.replicate (s-u.length) none

theorem prescribed (T : Trace s n μ) (j : Fin 3) :
    PackedPool.Prescribed s n μ (fun q i => (T.plan q i).filter fun b => decide (b.held = j))
      (moves T j) := by
  intro q hq i
  obtain ⟨Q,y,e,h⟩ := chosen_ok (fun b => decide (b.held = j)) (T.data.policy q i) (T.data.ranks q i)
  have top := h.trans (SingleRun.play_limit _ _ (T.data.distinct q hq i))
  unfold moves
  simp only [← e]
  refine ⟨?_,fun b hb => T.data.rounded q hq i b (List.mem_filter.mp hb).1,?_⟩
  · rw [List.length_append,List.length_replicate]; omega
  · exact ⟨Fin s,inferInstance,Q,y,_,.refl _⟩

def pairs (n : ℕ) (bands : List ℕ) :=
  bands.reverse.flatMap fun b => (Trace.bandPairs n b).reverse

def paid (T : Trace s n μ) (j : Fin 3) (bands : List ℕ) :=
  ((pairs n bands).map (fun q =>
    (((heldCount j false (T.plan q false) + heldCount j true (T.plan q true)):ℕ):ℝ) *
      Gains.step logarithm (frac ℝ q))).sum

theorem valid {bands : List ℕ} {q : Pair} (h : q ∈ pairs n bands) : q.Valid := by
  obtain ⟨_,_,h⟩ := List.mem_flatMap.mp h
  exact (Trace.band_mem (List.mem_reverse.mp h)).1

theorem paid_nonneg (T : Trace s n μ) (j : Fin 3) (bands : List ℕ) :
    0 ≤ paid T j bands := by
  apply List.sum_nonneg
  intro v hv
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hv
  have h := (Dyadic.frac_spec (K := ℝ) (valid hq))
  refine mul_nonneg (by positivity) ?_
  change 0 ≤ -log (1-frac ℝ q)
  exact neg_nonneg.mpr (Real.log_nonpos (by linarith [h.2.1]) (by linarith [h.1]))

theorem merge_pairs (n : ℕ) (l : List (List ℕ)) :
    l.reverse.flatMap (pairs n) = pairs n l.flatten := by
  induction l with
  | nil => simp [pairs]
  | cons b l ih =>
    rw [List.reverse_cons,List.flatMap_append,List.flatMap_singleton,ih,List.flatten_cons]
    simp only [pairs,List.reverse_append,List.flatMap_append]

theorem sum_paid (T : Trace s n μ) (j : Fin 3) (hn : 257 ≤ n) :
    ((SingleRun.mesh n).reverse.map (paid T j)).sum =
      ((Dyadic.schedule (level n) n).map (fun q =>
        (((heldCount j false (T.plan q false) + heldCount j true (T.plan q true)):ℕ):ℝ) *
          Gains.step logarithm (frac ℝ q))).sum := by
  let f := fun q =>
    (((heldCount j false (T.plan q false) + heldCount j true (T.plan q true)):ℕ):ℝ) *
      Gains.step logarithm (frac ℝ q)
  have h (l : List (List ℕ)) :
      (l.map (paid T j)).sum = ((l.flatMap (pairs n)).map f).sum := by
    induction l with
    | nil => simp
    | cons u l ih =>
      rw [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,List.sum_append,ih]
      rfl
  rw [h,merge_pairs,SingleRun.mesh,
    BlockVariance.groups_flat (Nat.mul_pos (Population.mesh_size hn).1 (Population.ell_pos _)),
    List.range_eq_range']
  change ((ReaderPolicy.DyadicBlock.itinerary (level n) 0 n).map f).sum = _
  rw [SharpGains.itinerary_eq,List.map_reverse,List.sum_reverse]

def selected (j : Fin 3) (bs : List Batch) := bs.filter (fun b => decide (b.held = j))

def actual (T : Trace s n μ) (j : Fin 3) (q : Pair) (i : Bool) :=
  ((selected j (T.plan q i)).map (fun b => log (factor b (spend q i)))).sum

def debt (T : Trace s n μ) (j : Fin 3) (bands : List ℕ) :=
  paid T j bands -
    ((pairs n bands).map (fun q => actual T j q false + actual T j q true)).sum

private theorem cap (hn : 0 < n) (hs : s ≤ 2*n^5) :
    log ((s:ℝ)+1) ≤ 7*ell n*log 2 := by
  have h : s+1 ≤ 2^(7*ell n) := calc
    s+1 ≤ n^5*4 := by have := Nat.pow_pos (n:=5) hn; omega
    _ ≤ (2^ell n)^5 * 2^2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Population.ell_lower n) _)
    _ ≤ _ := by
      rw [← Nat.pow_mul, ← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by have := Population.ell_pos n; omega)
  have e := Real.log_le_log (by positivity : (0:ℝ) < s+1)
    (show (s:ℝ)+1 ≤ 2^(7*ell n) by exact_mod_cast h)
  rw [Real.log_pow,Nat.cast_mul,Nat.cast_ofNat] at e
  exact e

private theorem local_bound (T : Trace s n 0) (j : Fin 3) (q : Pair) (hq : q.Valid)
    (i : Bool) (hn : 0 < n) (hs : s ≤ 2*n^5) :
    let D := (heldCount j i (T.plan q i):ℝ)*Gains.step logarithm (frac ℝ q) - actual T j q i
    0 ≤ D ∧ D ≤ 7*ell n*log 2*(T.plan q i).length := by
  have local_bound (b : Batch) (hb : b ∈ T.plan q i) :
      let d := (retained b i:ℝ)*Gains.step logarithm (frac ℝ q) - log (factor b (spend q i))
      0 ≤ d ∧ d ≤ 7*ell n*log 2 := by
    obtain ⟨_,_,_,lo,hi⟩ := batch T hn hq i b hb
    have bound := cap hn ((SingleRun.active_bound (T.data.policy q i) b hb).trans hs)
    exact ⟨sub_nonneg.mpr (sub_nonpos.mp hi),by linarith⟩
  unfold actual selected heldCount
  generalize T.plan q i = bs at *
  induction bs with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨ll,lu⟩ := local_bound b List.mem_cons_self
    obtain ⟨lo,hi⟩ := ih (fun x hx => local_bound x (List.mem_cons_of_mem _ hx))
    have pos := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
    have nn : 0 ≤ 7*ell n*log 2 := by positivity
    by_cases e : b.held = j
    · simp only [List.filter_cons,decide_eq_true_eq,e,ite_true,List.map_cons,List.sum_cons,
        List.length_cons,Nat.cast_add,Nat.cast_one]
      constructor <;> linarith
    · simp only [List.filter_cons,decide_eq_true_eq,e,ite_false,List.map_cons,List.sum_cons,
        List.length_cons,Nat.cast_add,Nat.cast_one,zero_add]
      constructor <;> linarith

theorem group_eq (T : Trace s n μ) (bands : List ℕ) :
    T.group bands = (pairs n bands).flatMap T.pair := by
  rw [pairs,List.flatMap_assoc]
  rfl

theorem debt_bound (T : Trace s n 0) (j : Fin 3) (bands : List ℕ) (hn : 0 < n)
    (hs : s ≤ 2*n^5) :
    0 ≤ debt T j bands ∧ debt T j bands ≤ 7*ell n*log 2*(T.group bands).length := by
  have h : ∀ q ∈ pairs n bands, q.Valid := fun _ h => valid h
  rw [group_eq,debt,paid]
  generalize pairs n bands = ps at *
  induction ps with
  | nil => simp
  | cons q ps ih =>
    obtain ⟨l,u⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    obtain ⟨l₁,u₁⟩ := local_bound T j q (h q List.mem_cons_self) false hn hs
    obtain ⟨l₂,u₂⟩ := local_bound T j q (h q List.mem_cons_self) true hn hs
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append,Nat.cast_add]
    have e : (T.pair q).length = (T.plan q false).length + (T.plan q true).length :=
      List.length_append
    rw [e,Nat.cast_add]
    simp only [Nat.cast_add] at l u
    constructor <;> linarith

private def delta (x : PackedPool.History) :=
  log (PackedPool.output x:ℝ) - log (PackedPool.input x:ℝ)

private theorem append_delta {x y : PackedPool.History} (hx : PackedPool.Valid x)
    (hy : PackedPool.Valid y) : delta (x++y) = delta x + delta y := by
  obtain ⟨a,b⟩ := PackedPool.positive hx
  obtain ⟨c,d⟩ := PackedPool.positive hy
  rw [delta,delta,delta,PackedPool.output_append,PackedPool.input_append,
    Nat.cast_mul,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  ring

private theorem flat_delta {α : Type} (l : List α) (f : α → PackedPool.History)
    (ok : ∀ i ∈ l, PackedPool.Valid (f i)) :
    PackedPool.Valid (l.flatMap f) ∧ delta (l.flatMap f) = (l.map (delta ∘ f)).sum := by
  induction l with
  | nil => simp [PackedPool.Valid,delta,PackedPool.output,PackedPool.input]
  | cons i l ih =>
    obtain ⟨vl,e⟩ := ih (fun j h => ok j (List.mem_cons_of_mem _ h))
    have vi := ok i List.mem_cons_self
    rw [List.flatMap_cons,append_delta vi vl,e]
    exact ⟨vi.join vl,rfl⟩

private theorem pair_ok (w : PackedPool.Moves) {q : Pair} (hq : q.Valid) (i : Bool) :
    PackedPool.Valid (PackedPool.batch (spend q i) (w q i)) := by
  intro b hb
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
  have h := hq.1
  cases i <;> simp [spend] <;> omega

private theorem flat_sum {α β : Type} (l : List α) (f : α → List β) (g : β → ℝ) :
    ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih]
    rfl

private theorem pool_delta (w : PackedPool.Moves) (n : ℕ) (bands : List ℕ) :
    ((PackedPool.contraction w (level n) (ell n) bands).map delta).sum =
      ((pairs n bands).map (delta ∘ PackedPool.pairHistory w)).sum := by
  let f := PackedPool.intervalHistory w (level n)
  have intervals (b : ℕ) :
      PackedPool.Valid (f b) ∧ delta (f b) =
        ((Trace.bandPairs n b).map (delta ∘ PackedPool.pairHistory w)).sum := by
    apply flat_delta (Trace.bandPairs n b) (PackedPool.pairHistory w)
    intro p hp
    have hv := (Trace.band_mem hp).1
    exact (pair_ok w hv false).join (pair_ok w hv true)
  let g := delta ∘ f
  have blocks (l : List ℕ) : delta (PackedPool.blockHistory w (level n) l) = (l.map g).sum :=
    (flat_delta l f (fun b _ => (intervals b).1)).2
  rw [PackedPool.contraction,List.map_map,List.map_reverse,List.sum_reverse,
    pairs,flat_sum,List.map_reverse,List.sum_reverse]
  have eq : delta ∘ PackedPool.blockHistory w (level n) = fun l => (l.map g).sum :=
    funext blocks
  erw [eq,← flat_sum _ (id : List ℕ → List ℕ) g,List.flatMap_id,
    BlockVariance.parts_flat (Nat.pow_pos (Population.ell_pos _))]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b _
  rw [List.map_reverse,List.sum_reverse]
  exact (intervals b).2

private theorem rank_append (l m : List Batch) (j : Fin 3) :
    log (ranks (selected j (l++m)):ℝ) =
      log (ranks (selected j l):ℝ) + log (ranks (selected j m):ℝ) := by
  have h : ranks (selected j (l++m)) = ranks (selected j l) * ranks (selected j m) := by
    rw [selected,List.filter_append,ranks,List.map_append,List.prod_append]
    rfl
  rw [h,Nat.cast_mul]
  exact Real.log_mul (by exact_mod_cast (ranks_pos _).ne') (by exact_mod_cast (ranks_pos _).ne')

theorem pooled_group (T : Trace s n μ) (j : Fin 3) (bands : List ℕ) (w : PackedPool.Moves)
    (hw : ∀ q : Pair, q.Valid → ∀ i,
      Realized ((T.plan q i).filter fun b => decide (b.held = j)) (w q i)) :
    let xs := PackedPool.contraction w (level n) (ell n) bands
    (xs.map (fun x => log (PackedPool.output x:ℝ) - log (PackedPool.input x:ℝ))).sum +
      log (ranks ((T.group bands).filter fun b => decide (b.held = j)):ℝ) =
      paid T j bands - debt T j bands := by
  change ((PackedPool.contraction w (level n) (ell n) bands).map delta).sum +
      log (ranks (selected j (T.group bands)):ℝ) = _
  rw [pool_delta,group_eq,debt,sub_sub_cancel]
  have pair (q : Pair) (hq : q.Valid) :
      delta (PackedPool.pairHistory w q) + log (ranks (selected j (T.pair q)):ℝ) =
        actual T j q false + actual T j q true := by
    have e (i : Bool) : delta (PackedPool.batch (spend q i) (w q i)) +
        log (ranks (selected j (T.plan q i)):ℝ) = actual T j q i :=
      pool_eq (by have := hq.1; cases i <;> simp [spend] <;> omega) (hw q hq i)
    erw [Trace.pair,rank_append,PackedPool.pairHistory,
      append_delta (pair_ok w hq false) (pair_ok w hq true),add_add_add_comm,e,e]
  have h : ∀ q ∈ pairs n bands, q.Valid := fun _ h => valid h
  generalize pairs n bands = ps at *
  induction ps with
  | nil => simp [ranks,selected]
  | cons q ps ih =>
    rw [List.flatMap_cons,rank_append,List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,
      add_add_add_comm,ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    exact congrArg (· + _) (pair q (h q List.mem_cons_self))

end
end ThinMatmul.ZeroTilt
