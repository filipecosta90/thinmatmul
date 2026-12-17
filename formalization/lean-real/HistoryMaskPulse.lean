import HistoryMaskTerms
/-! Supply the actual held coordinate, proposed digit and prefix and suffix
values to the costed residue test. The prefix condition is inductive and
starts empty. -/
set_option maxHeartbeats 900000
namespace ThinMatmul.ChainRows.Prefix.HistoryCost.Mask
open PackedHistory (History Batch Rank empty push ts digit width lengths residue xTerm yTerm zTerm)
open PackedRestriction (Tag Slot)
open PackedDigit (Allowed value Triple)
variable {B H N : ℕ} {b : Batch} {l : List Batch} {p : PackedHistory.Columns} {u : Slot}

def prior (B N : ℕ) (p : PackedHistory.Columns) :=
  ∀ a i, (p a i).length ≤ N ∧ ∀ x ∈ p a i, Allowed B x

theorem begin (B : ℕ) : prior B 0 empty := by simp [prior,empty]

theorem next (h : prior B N p) (hb : 4 ≤ B) (r : Rank b) :
    prior B (N+1) (push B p r) := by
  intro a i
  obtain ⟨e,t⟩ := h a i
  unfold push PackedHistory.chunk
  split
  · refine ⟨by simp [e],?_⟩
    intro x hx
    rcases List.mem_append.mp hx with h|h
    · exact t _ h
    obtain rfl := List.mem_singleton.mp h
    exact PackedHistory.allowed hb _ _
  · simp only [List.append_nil]
    exact ⟨by omega,t⟩

def slotBound (H : ℕ) (u : Slot) :=
  ∀ i, (u.1 i).natAbs ≤ 2^H ∧ (u.2.1 i).natAbs ≤ 2^H ∧ (u.2.2 i).natAbs ≤ 2^H

def row (a : Fin 3) (b : Batch) (u : Slot) (i : ℕ) :=
  if a = b.held then u.1 i else if a = b.left then u.2.1 i else u.2.2 i

def index (a : Fin 3) (b : Batch) (t : Triple) :=
  if a = b.held then t.1 else if a = b.left then t.2.1 else t.2.2

def fields (B : ℕ) (l : List Batch) (a : Fin 3) (p : PackedHistory.Columns)
    (r : Rank b) (u : Slot) (i : ℕ) : Word.Inputs :=
  ⟨Word.put (ts B l b i),Word.put (row a b u i),
    Word.put (value B (p b.held i)),Word.put (digit B r i)⟩

def code (B : ℕ) (l : List Batch) (a : Fin 3) (p : PackedHistory.Columns)
    (r : Rank b) (u : Slot) : Word :=
  Word.encoded (Word.put B) a b ((List.range (width B b)).map (fields B l a p r u))

theorem code_ok (B : ℕ) (l : List Batch) (a : Fin 3) (p : PackedHistory.Columns)
    (r : Rank b) (u : Slot) (t : Triple) :
    decide ((code B l a p r u).val = index a b t) = pulse B l a p r u t := by
  simp only [code,Word.encoded,Word.localMark_val,List.map_map]
  by_cases e : a = b.held
  · simp only [index,pulse,ite_eq_left e,residue]
    congr 4
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply,Word.term,Word.pair,fields,row,ite_eq_left e,Word.held_val,Word.put,xTerm]
  by_cases d : a = b.left
  · simp only [index,pulse,ite_eq_right e,ite_eq_left d,residue]
    congr 4
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply,Word.term,Word.pair,fields,row,ite_eq_right e,ite_eq_left d,
      Word.y_val,Word.put,yTerm]
  · simp only [index,pulse,e,d,ite_false,residue]
    congr 4
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply,Word.term,Word.pair,fields,row,e,d,
      ite_false,Word.z_val,Word.put,zTerm]

theorem pow_cap {e : ℕ} (hb : B ≤ 2^H) (le : e ≤ N+1) :
    B^e ≤ 2^(H*(N+1)) := by
  rw [pow_mul]
  exact (Nat.pow_le_pow_left hb e).trans (Nat.pow_le_pow_right (Nat.two_pow_pos _) le)

theorem value_bound {w : List ℤ} (hb : 4 ≤ B) (sb : B ≤ 2^H) (len : w.length ≤ N+1)
    (ha : ∀ x ∈ w, Allowed B x) : (value B w).natAbs ≤ 2^(H*(N+1)) := by
  obtain ⟨a,c⟩ := PackedDigit.suffix_bounds (show 2 ≤ (B:ℤ) by omega) _ ha
  have z : (B:ℤ)^w.length ≤ ((2^(H*(N+1)) : ℕ):ℤ) := by
    exact_mod_cast pow_cap sb len
  omega

theorem field_bound (hb : 4 ≤ B) (sb : B ≤ 2^H) (hp : prior B N p)
    (hu : slotBound H u) (a : Fin 3) (r : Rank b) (i : ℕ) (hl : l.length ≤ N) :
    Word.bounded (H*(N+1)+1) (fields B l a p r u i) := by
  have s : 2^H ≤ (2:ℕ)^(H*(N+1)) :=
    Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  refine ⟨Word.put_size ?_,Word.put_size ?_,Word.put_size ?_,Word.put_size ?_⟩
  · rw [ts,Int.natAbs_pow,Int.natAbs_natCast]
    exact pow_cap sb ((List.countP_le_length.trans hl).trans (Nat.le_succ _))
  · apply Nat.le_trans _ s
    unfold row
    split
    · exact (hu i).1
    · split
      · exact (hu i).2.1
      · exact (hu i).2.2
  · exact value_bound hb sb ((hp _ _).1.trans (Nat.le_succ _)) (hp _ _).2
  · have := PackedHistory.allowed hb r i
    unfold Allowed at this
    omega

def complexity (N H S : ℕ) := 20*(64*(H*(N+1)+1+1)+1)*(S+1)^2

theorem code_size (hb : 4 ≤ B) (sb : B ≤ 2^H) (hp : prior B N p)
    (hu : slotBound H u) (a : Fin 3) (r : Rank b) (hl : l.length ≤ N) :
    (code B l a p r u).size ≤ complexity N H b.s := by
  have base : (Word.put B).size ≤ H*(N+1)+1 := by
    apply Word.put_size
    exact sb.trans (Nat.pow_le_pow_right (by decide)
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  unfold code
  refine Nat.le_trans (Word.encoded_size base _ _ _ ?_) ?_
  · intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact field_bound hb sb hp hu a r i hl
  · rw [List.length_map,List.length_range]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.succ_le_succ (PackedHistory.width_spec hb b).1) _)

end ThinMatmul.ChainRows.Prefix.HistoryCost.Mask
