import ThinMatmul.PowerFormula

/-!
The first forms in Section 3. Expand unretained rows into coordinate reads
and one scalar per occurrence. The list of reads can have repetitions.
Its length is bounded before any cancellation or sharing.
-/
namespace ThinMatmul.PowerFormula
open Lean.Grind ThinMatmul.ScanCircuit ThinMatmul.WeightedRows ThinMatmul.ScanCost
open ThinMatmul.PacketRecovery (requested requested_size)

universe u
variable {I J R T O : Type} {K : Type u}

abbrev Key (I R : Type) := List I ⊕ List R

namespace Seed
variable (S : Seed K I J R T O)

def letters (r : R) := if S.mark r then S.N.inputs.entries else [S.entry r]

def expand : List R → List (List I)
  | [] => [[]]
  | r::rs => (S.letters r).flatMap fun i => (expand rs).map (i :: ·)

theorem expand_length (rs : List R) :
    (S.expand rs).length = S.N.inputs.size ^ rs.countP S.mark := by
  induction rs with
  | nil => simp [expand]
  | cons r rs ih =>
    rw [expand, List.length_flatMap]
    simp only [List.length_map, ih, List.map_const', List.sum_replicate_nat, List.countP_cons]
    cases h : S.mark r <;> simp [letters, h, Schedule.size, Nat.pow_succ, Nat.mul_comm]

theorem expand_mem (rs : List R) {is : List I} (h : is ∈ S.expand rs) :
    is ∈ words S.N.inputs.entries rs.length := by
  induction rs generalizing is with
  | nil => simpa [expand, words] using h
  | cons r rs ih =>
    rw [expand] at h
    obtain ⟨i, _, h⟩ := List.mem_flatMap.mp h
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
    exact List.mem_flatMap.mpr ⟨i, S.N.inputs.covers i, List.mem_map.mpr ⟨s, ih hs, rfl⟩⟩

def pool (a b d : Nat) : List (Key I R) :=
  (words S.N.inputs.entries d).map Sum.inl ++
    (requested S.N.outputs.entries S.mark a b d).map Sum.inr

theorem pool_size {a b : Nat} (ha : 0 < a) (hb : 0 < b)
    (hm : S.N.outputs.entries.countP (fun x => !S.mark x) = S.N.inputs.size)
    (gap : 16^b * (S.N.outputs.entries.countP S.mark)^a ≤ S.N.inputs.size^a) (d : Nat) :
    (S.pool a b d).length * 8^d ≤ S.N.inputs.size^d * (8^d+1) := by
  have h := (word_counts _ _ ha hb hm rfl gap d).1
  rw [pool, List.length_append, List.length_map, List.length_map, requested_size, words_length,
    Nat.add_mul, Nat.mul_add, Nat.mul_one]
  exact Nat.add_le_add_left h _

theorem pool_distinct (a b d : Nat) : (S.pool a b d).Nodup := by
  have l := words_nodup _ S.N.inDistinct d
  have r : (requested S.N.outputs.entries S.mark a b d).Nodup :=
    List.filter_sublist.nodup (words_nodup _ S.N.outDistinct d)
  refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
  · simpa [List.Nodup, List.pairwise_map] using l
  · simpa [List.Nodup, List.pairwise_map] using r
  · intro x hx y hy
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
    simp

def pieces (a b d : Nat) (rs : List R) : List (Key I R) :=
  if cutoff (a*d) b ≤ rs.countP S.mark then [Sum.inr rs]
  else (S.expand rs).map Sum.inl

theorem pieces_mem {a b d : Nat} {rs : List R} (h : rs.length = d) {k : Key I R}
    (hk : k ∈ S.pieces a b d rs) : k ∈ S.pool a b d := by
  unfold pieces at hk
  apply List.mem_append.mpr
  split at hk
  · rename_i enough
    obtain rfl := List.mem_singleton.mp hk
    exact .inr (List.mem_map.mpr ⟨rs, List.mem_filter.mpr
      ⟨(mem_words _ _ _).mpr ⟨h, fun r _ => S.N.outputs.covers r⟩, decide_eq_true enough⟩, rfl⟩)
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hk
    exact .inl (List.mem_map.mpr ⟨v, h ▸ S.expand_mem _ hv, rfl⟩)

theorem pieces_size (hm : 0 < S.N.inputs.size) (a b d : Nat) (rs : List R) :
    (S.pieces a b d rs).length ≤ S.N.inputs.size ^ (cutoff (a*d) b - 1) := by
  unfold pieces
  split
  · exact Nat.pow_pos hm
  · rw [List.length_map, expand_length]
    exact Nat.pow_le_pow_right hm (by omega)

/-- A request specifies a wire word and one key in the shared pool.
The scalar attached to a request is determined by these indices. -/
def requests (a b d : Nat) : List (List T × Key I R) :=
  (words S.wires d).flatMap (fun t =>
    (S.pieces a b d (t.map S.choose)).map (t, ·))

theorem requests_mem {a b d : Nat} {q : List T × Key I R}
    (hq : q ∈ S.requests a b d) :
    q.1 ∈ words S.wires d ∧ q.2 ∈ S.pool a b d := by
  obtain ⟨t, ht, h⟩ := List.mem_flatMap.mp hq
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
  exact ⟨ht, S.pieces_mem (by simp [((mem_words _ _ _).mp ht).1]) hk⟩

theorem requests_size (hm : 0 < S.N.inputs.size) (a b d : Nat) :
    (S.requests a b d).length ≤ S.wires.length^d *
      S.N.inputs.size ^ (cutoff (a*d) b - 1) := by
  rw [requests, ← words_length, List.length_flatMap]
  generalize words S.wires d = l
  induction l with
  | nil => simp
  | cons t l ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm (_ * _)]
    simp only [List.length_map] at ih ⊢
    exact Nat.add_le_add (S.pieces_size hm a b d (t.map S.choose)) ih

variable [CommRing K]

def Plain := ∀ r, S.mark r = false → ∀ x : I → K,
    ScanCircuit.dot S.N.inputs.entries S.A r x = x (S.entry r)

def factor (r : R) (i : I) := if S.mark r then S.A r i else 1

theorem expand_eval (h : S.Plain) (rs : List R) (x : List I → K) :
    sumOn (S.expand rs) (fun i => coeff S.factor rs i * x i) =
    tensor S.N.inputs.entries S.A rs x := by
  induction rs generalizing x with
  | nil => simp [expand, coeff, tensor]; grind
  | cons r rs ih =>
    rw [expand, sum_flat, tensor]
    simp only [sum_map, coeff, List.zip_cons_cons, List.map_cons, List.prod_cons,
      Semiring.mul_assoc, sumOn_mul]
    unfold coeff at ih
    simp only [ih]
    cases hmark : S.mark r with
    | false => rw [h _ hmark]; simp [letters, factor, hmark]; grind
    | true => simp [letters, factor, hmark, ScanCircuit.dot]

def weight (rs : List R) : Key I R → K
  | .inl is => coeff S.factor rs is
  | .inr _ => 1

def value (x : List I → K) (scan : List R → K) : Key I R → K
  | .inl is => x is
  | .inr rs => scan rs

theorem pieces_eval (h : S.Plain) {a b d : Nat} (x : List I → K) (scan : List R → K)
    (hs : ∀ rs, rs.length = d → cutoff (a*d) b ≤ rs.countP S.mark →
      scan rs = tensor S.N.inputs.entries S.A rs x)
    (rs : List R) (hl : rs.length = d) :
    sumOn (S.pieces a b d rs) (fun k => S.weight rs k * value x scan k) =
      tensor S.N.inputs.entries S.A rs x := by
  unfold pieces
  split
  · rename_i high
    simp only [sumOn_cons, sumOn_nil, weight, value, hs rs hl high]
    grind
  · rw [sum_map]
    exact S.expand_eval h rs x

end Seed
end ThinMatmul.PowerFormula
