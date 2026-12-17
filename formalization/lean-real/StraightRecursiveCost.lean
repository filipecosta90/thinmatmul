import StraightUniformPacket

/-! Total conditional-expectation arithmetic for one packet encoder.
The trace includes the two graphs used at each recursive doubling. -/
namespace ThinMatmul.Sampler.Greedy
open ScanCost
variable {p q : List Matrix} {s t a b c d w D k x y : Nat}

theorem Budget.mono (h : Budget p s a x) (st : s ≤ t) (ab : a ≤ b) (xy : x ≤ y) :
    Budget p t b y := by
  have inc := Nat.mul_le_mul ab st
  have raise {v u : Nat} (le : v ≤ u) := Nat.pow_le_pow_right (by decide : 0 < 2) le
  refine ⟨Nat.le_trans h.trials (Nat.mul_le_mul st ab),
    Nat.le_trans h.arithmetic (Nat.mul_le_mul (Nat.mul_le_mul st ab)
      (Nat.mul_le_mul (raise xy) (Nat.add_le_add_right st 1))),
    fun m hm r hr i hi => Nat.le_trans (h.alphabet m hm r hr i hi) ab,
    fun m hm r hr v hv => Nat.le_trans (h.product m hm r hr v hv) (raise inc),
    fun m hm l hl => Nat.le_trans (h.sums m hm l hl) (raise (Nat.add_le_add xy inc)),?_⟩
  intro i hi
  rw [Nat.pow_mul]
  exact Nat.le_trans (Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) _)
    (Nat.pow_le_pow_right (Nat.two_pow_pos _) hi)

theorem Budget.append (h : Budget p s a x) (g : Budget q t a x) :
    Budget (p++q) (s+t) a x := by
  have l := h.mono (Nat.le_add_right s t) (Nat.le_refl _) (Nat.le_refl _)
  have r := g.mono (Nat.le_add_left t s) (Nat.le_refl _) (Nat.le_refl _)
  constructor
  · rw [List.length_append,Nat.add_mul]
    exact Nat.add_le_add h.trials g.trials
  · rw [List.map_append,List.sum_append_nat,Nat.add_mul,Nat.add_mul]
    exact Nat.add_le_add
      (Nat.le_trans h.arithmetic (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.add_le_add_right (Nat.le_add_right s t) 1))))
      (Nat.le_trans g.arithmetic (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.add_le_add_right (Nat.le_add_left t s) 1))))
  · intro z hz
    cases List.mem_append.mp hz with
    | inl a => exact l.alphabet z a
    | inr a => exact r.alphabet z a
  · intro z hz
    cases List.mem_append.mp hz with
    | inl a => exact l.product z a
    | inr a => exact r.product z a
  · intro z hz
    cases List.mem_append.mp hz with
    | inl a => exact l.sums z a
    | inr a => exact r.sums z a
  · exact l.threshold

theorem Budget.empty (s a x : Nat) : Budget [] s a x := by
  constructor
  · simp
  · simp
  · simp
  · simp
  · simp
  · intro i hi
    rw [Nat.pow_mul]
    exact Nat.le_trans (Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) _)
      (Nat.pow_le_pow_right (Nat.two_pow_pos _) hi)

def codeTables : Nat → List Matrix
  | 0 => []
  | j+1 => codeTables j ++ (graphTables (2^j)).2 ++ (graphTables (2*(2^j))).2

theorem code_budget (j : Nat) :
    Budget (codeTables j) (96*2^j) (2^j) (4*2^j) := by
  induction j with
  | zero => exact Budget.empty ..
  | succ j ih =>
    have p := (graph_budget (2^j)).2
    have q := (graph_budget (2*2^j)).2
    have a := (ih.append p).mono (Nat.le_refl _) (show 2^j ≤ 2*2^j by omega)
      (show 4*2^j ≤ 4*(2*2^j) by omega)
    rw [codeTables,Nat.pow_succ']
    exact (a.append q).mono (by omega) (Nat.le_refl _) (Nat.le_refl _)

def allTables (d D k : Nat) :=
  if 4 ≤ d then
    let j := (d/4).log2
    codeTables j ++ (packetTables (2^j) d k D).2
  else []

theorem total_budget (d D k : Nat) :
    Budget (allTables d D k) ((96+D)*d) d (2*d) := by
  unfold allTables
  split
  · rename_i large
    let j := (d/4).log2
    have h : 2^j ≤ d/4 := Nat.log2_self_le (by omega)
    have code := (code_budget j).mono (show 96*2^j ≤ 96*d by omega)
      (show 2^j ≤ d by omega) (show 4*2^j ≤ 2*d by omega)
    have packets := (packet_budget (2^j) d k D).2.mono (Nat.le_refl _)
      (show 4*2^j ≤ d by omega) (show d+4*2^j ≤ 2*d by omega)
    rw [Nat.add_mul]
    exact code.append packets
  · exact Budget.empty ..

theorem total_arithmetic (d D k : Nat) :
    ((allTables d D k).map cost).sum ≤ ((96+D)*d*d)*2^(2*d)*((96+D)*d+1) ∧
    ∀ q ∈ allTables d D k, ∀ l : Matrix, l.Sublist q →
      value l < 2^(2*d + d*((96+D)*d) + 1) := by
  have h := total_budget d D k
  rw [Nat.mul_assoc _ (2^(2*d))]
  exact ⟨h.arithmetic, fun q hq l hl => Nat.lt_of_le_of_lt (h.sums q hq l hl)
    (by rw [Nat.pow_succ];have := Nat.two_pow_pos (2*d+d*((96+D)*d));omega)⟩

end ThinMatmul.Sampler.Greedy
