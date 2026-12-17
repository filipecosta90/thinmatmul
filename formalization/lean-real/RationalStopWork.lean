import RationalStopPlan

/-! Compute all score decisions once. A table row is a word and a cyclic
start, including start zero for the empty word. Count the actual integer
additions, multiplications, and comparisons. Address generation and table
lookup are separate from this arithmetic count. -/
set_option autoImplicit false
namespace ThinMatmul.RationalStop.Integer
open WindowPower WeightedScan WeightedRows
variable {S : Type}

abbrev Key (S : Type) := List S × ℕ

def keys (s : Schedule S) (t : ℕ) : List (Key S) :=
  (List.range (t+1)).flatMap fun j => (words s.entries j).flatMap fun w =>
    (List.range (j+1)).map (w,·)

theorem key_iff (s : Schedule S) (t : ℕ) (w : List S) (i : ℕ) :
    (w,i) ∈ keys s t ↔ w.length ≤ t ∧ i ≤ w.length := by
  simp only [keys,List.mem_flatMap,List.mem_range,List.mem_map,Prod.mk.injEq,
    Nat.lt_succ_iff,mem_words]
  constructor
  · rintro ⟨j,hj,u,⟨hu,_⟩,k,hk,rfl,rfl⟩
    exact ⟨hu.trans_le hj,hu.symm ▸ hk⟩
  rintro ⟨le,hi⟩
  exact ⟨_,le,w,⟨rfl,fun x _ => s.covers x⟩,i,hi,rfl,rfl⟩

def table (s : Schedule S) (t : ℕ) (a : Axis S) : List (Key S × Answer) :=
  (keys s t).map fun k => (k,probe a k.1 k.2)

theorem read [DecidableEq S] (s : Schedule S) (t : ℕ) (a : Axis S)
    (w : List S) (i : ℕ) (le : w.length ≤ t) (hi : i ≤ w.length) :
    ScanCircuit.lookup (w,i) ⟨false,false,0⟩ (table s t a) = probe a w i :=
  ScanCircuit.lookup_map _ (fun k : Key S => probe a k.1 k.2) _
    ((key_iff s t w i).mpr ⟨le,hi⟩)

def tables (s : Schedule S) (t : ℕ) (ps : List (Panel S)) :=
  ps.map fun p => (table s t (p.scores true),table s t (p.scores false))

def ops (l : List (Key S × Answer)) := (l.map fun x => x.2.ops).sum

def work (s : Schedule S) (t : ℕ) (ps : List (Panel S)) :=
  ((tables s t ps).map fun x => ops x.1 + ops x.2).sum

private theorem sum_le {X : Type} (l : List X) (f : X → ℕ) (k : ℕ)
    (h : ∀ x ∈ l, f x ≤ k) : (l.map f).sum ≤ l.length*k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (ih fun x hx => h x (List.mem_cons_of_mem _ hx)) (h a List.mem_cons_self)

theorem key_count (s : Schedule S) (t : ℕ) (p : 0 < s.size) :
    (keys s t).length ≤ (t+1)^2*s.size^t := by
  rw [keys,List.length_flatMap]
  apply le_trans (sum_le _ _ (s.size^t*(t+1)) ?_)
  · rw [List.length_range]; exact le_of_eq (by ring)
  intro j hj
  have h := Nat.le_of_lt_succ (List.mem_range.mp hj)
  simp only [List.length_flatMap,List.length_map,List.length_range,
    List.map_const',List.sum_replicate_nat,ScanCircuit.words_length]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right p h) (Nat.succ_le_succ h)

theorem table_work (s : Schedule S) (t : ℕ) (a : Axis S) (p : 0 < s.size) :
    ops (table s t a) ≤ 2*(t+1)^3*s.size^t := by
  rw [ops,table,List.map_map]
  apply le_trans (sum_le _ _ (2*(t+1)) ?_)
  · exact (Nat.mul_le_mul_right _ (key_count s t p)).trans_eq (by ring)
  intro z hz
  simp only [Function.comp_apply,probes]
  exact Nat.mul_le_mul_left 2 (Nat.succ_le_succ ((key_iff s t z.1 z.2).mp hz).1)

theorem scan_work (s : Schedule S) (t : ℕ) (ps : List (Panel S)) (p : 0 < s.size) :
    work s t ps ≤ 4*ps.length*(t+1)^3*s.size^t := by
  rw [work,tables,List.map_map]
  apply le_trans (sum_le _ _ (2*(t+1)^3*s.size^t + 2*(t+1)^3*s.size^t) ?_)
  · exact le_of_eq (by ring)
  exact fun x _ => Nat.add_le_add (table_work s t (x.scores true) p)
    (table_work s t (x.scores false) p)

theorem polynomial (s : Schedule S) (t : ℕ) (ps : List (Panel S)) (p : 2 ≤ s.size) :
    work s t ps ≤ 4*ps.length*(s.size^t)^4 := by
  have t' : t+1 ≤ s.size^t :=
    (Nat.lt_two_pow_self (n:=t)).trans_le (Nat.pow_le_pow_left p _)
  refine (scan_work s t ps (by omega)).trans ?_
  rw [show (s.size^t)^4 = (s.size^t)^3 * s.size^t by ring]
  exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left t' 3))) (by rw [mul_assoc (4*ps.length)])

private theorem term_le {X : Type} (f : X → ℕ) {l : List X} {a : X} (h : a ∈ l) :
    f a ≤ (l.map f).sum := by
  induction l with
  | nil => contradiction
  | cons b l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp h with rfl|h
    · exact Nat.le_add_right _ _
    exact (ih h).trans (Nat.le_add_left ..)

def Axis.height (s : Schedule S) (a : Axis S) :=
  a.offset.natAbs + (s.entries.map fun x => (a.step x).natAbs).sum

def height (s : Schedule S) (ps : List (Panel S)) :=
  1 + (ps.map fun p => (p.scores true).height s + (p.scores false).height s).sum

theorem height_le (s : Schedule S) {ps : List (Panel S)} {p : Panel S} (hp : p ∈ ps)
    (v : Bool) :
    let a := p.scores v
    a.offset.natAbs ≤ height s ps ∧ ∀ x, (a.step x).natAbs ≤ height s ps := by
  have small : (p.scores v).height s ≤ height s ps := by
    have q := term_le (fun p : Panel S => (p.scores true).height s + (p.scores false).height s) hp
    unfold height
    cases v <;> omega
  have all (x : S) := term_le (fun x => ((p.scores v).step x).natAbs) (s.covers x)
  unfold Axis.height at small
  exact ⟨by omega,fun x => (all x).trans (by omega)⟩

def bits (s : Schedule S) (ps : List (Panel S)) (t : ℕ) :=
  ((height s ps).log2+1) + ((t+1).log2+1)

theorem magnitude (s : Schedule S) {ps : List (Panel S)} {p : Panel S} (hp : p ∈ ps)
    (v : Bool) (t : ℕ) (x : List S) (hx : x.length ≤ t) (i : ℕ) :
    let a := p.scores v
    (((x.length:ℤ)*a.offset).natAbs < 2^bits s ps t) ∧
      ∀ j ≤ x.length, (run (fun k => stream a.step x (i+k)) j).total.natAbs < 2^bits s ps t := by
  intro a
  have cap := height_le s hp v
  have lt : t*height s ps < 2^bits s ps t := by
    rw [bits,pow_add,mul_comm]
    exact Nat.mul_lt_mul_of_le_of_lt
      (Nat.le_of_lt (Nat.lt_log2_self (n:=height s ps)))
      (Nat.lt_trans (Nat.lt_succ_self t) (Nat.lt_log2_self (n:=t+1)))
      (Nat.two_pow_pos _)
  constructor
  · rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact (Nat.mul_le_mul hx cap.1).trans_lt lt
  intro j hj
  have bound (k : ℕ) : (stream a.step x (i+k)).natAbs ≤ height s ps := by
    rw [stream]
    split
    · exact cap.2 _
    exact Nat.zero_le _
  exact (run_bound _ j _ bound).trans_lt
    ((Nat.mul_le_mul_right _ (hj.trans hx)).trans_lt lt)

end ThinMatmul.RationalStop.Integer
