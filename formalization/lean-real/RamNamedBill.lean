import RamNamed

/-! Operation counts for turning a supplied named template into a tape.
The backend costs are separate parameters. They include construction,
access to labels and source addresses, and evaluation of output functions
and equality. In particular a backend with very long numeric labels must
charge for accessing them, even when clipping them to zero.

A unit of the fixed indexing overhead covers a probe, a list cell visit,
or a record. The last term allows a full length scan for every operand.
Two visits per tape word cover writing and reading the tape. The bit
charge uses 128 single-bit operations per position per visit for copying,
increment, doubling, shifts, tag tests and comparisons. This is a list
and bit operation bound, independent of the representation of backend
labels. -/
namespace ThinMatmul.WordRAM.Named
open PackedRam (width width_bounds)
variable {a b c n t D G k s : ℕ}

def bits (u : Named a b c) := PackedRam.width (16*(u.emit.width a b c + 1))

def visits (u : Named a b c) :=
  u.comparisons + u.calls + 2*u.tape.length + (u.operands+1)*(u.emit.width a b c + 1)

def charge (u : Named a b c) (produce perQuery : ℕ) :=
  produce + u.visits * (perQuery + 128*u.bits)

theorem fits_bits (u : Named a b c) :
    u.tape.length < 2^u.bits ∧ ∀ z ∈ u.tape, z < 2^u.bits := by
  let n := u.emit.width a b c
  have large : 16*(n+1) ≤ 2^u.bits := (width_bounds (by omega : 2 ≤ 16*(n+1))).1
  have le : u.emit.width a b c ≤ n := le_rfl
  unfold tape
  constructor
  · have := Tape.words _ u.fits le
    omega
  intro z h
  have := Tape.word_bound _ u.fits le _ h
  omega

theorem bits_le (u : Named a b c) (small : u.emit.width a b c ≤ n) :
    u.bits ≤ 16*(n+1) := by
  let v := 16*(u.emit.width a b c + 1)
  have pos : 0 < v := by unfold v; omega
  have m : (v-1).log2 ≤ v-1 := by
    by_cases h : v-1 = 0
    · simp [h]
    have := Nat.log2_self_le h
    have := Nat.lt_two_pow_self (n:=(v-1).log2)
    omega
  exact (Nat.succ_le_of_lt (m.trans_lt (by omega : v-1 < v))).trans (by unfold v;omega)

theorem visits_bound (u : Named a b c) (small : u.emit.width a b c ≤ n) :
    u.visits ≤ 32*(n+1)^2 := by
  have len : u.tape.length ≤ 5 + 6*n := Tape.words _ u.fits small
  have ranges := small
  simp only [width,area,max_le_iff] at ranges
  have sites : u.operands ≤ 3*n := by unfold operands; omega
  have calls := u.calls_le.trans sites
  have tests := (u.comparisons_le small).trans (Nat.mul_le_mul_right n sites)
  have lengthTests := Nat.mul_le_mul (Nat.succ_le_succ sites) (Nat.succ_le_succ small)
  unfold visits
  nlinarith

def price (D G : ℕ) := G + 32*(D+1)^2 * (G+2048*(D+1))

theorem polynomial (u : Named a b c) (small : u.emit.width a b c ≤ D*(s))
    (pos : 0 < s) {produce perQuery : ℕ}
    (gen : produce ≤ G*(s)^k) (observe : perQuery ≤ G*(s)^k) :
    u.charge produce perQuery ≤ price D G * (s)^(k+3) := by
  let v := s
  have n : D*(s)+1 ≤ (D+1)*v := by unfold v;rw [add_mul,one_mul]; omega
  have vc : u.visits ≤ 32*(D+1)^2*v^2 := by
    rw [mul_assoc,← mul_pow]
    exact (u.visits_bound small).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left n 2))
  have grow : v ≤ v^(k+1) := Nat.le_self_pow (Nat.succ_ne_zero _) _
  have bc : 128*u.bits ≤ 2048*(D+1)*v^(k+1) := by
    rw [show 2048 = 128*16 by decide,mul_assoc (128*16),mul_assoc 128]
    exact Nat.mul_le_mul_left _ ((u.bits_le small).trans
      (Nat.mul_le_mul_left _ (n.trans (Nat.mul_le_mul_left _ grow))))
  have oc := observe.trans (Nat.mul_le_mul_left G
    (Nat.pow_le_pow_right pos (Nat.le_succ k)))
  have b := Nat.add_le_add oc bc
  unfold v at b vc
  rw [← add_mul] at b
  have g := gen.trans (Nat.mul_le_mul_left G
    (Nat.pow_le_pow_right pos (Nat.le_add_right k 3)))
  rw [charge,price,add_mul]
  apply Nat.add_le_add g
  exact (Nat.mul_le_mul vc b).trans (le_of_eq (by
    rw [mul_mul_mul_comm, ← pow_add,show 2+k.succ=k+3 by omega]))

theorem amortize (u : Named a b c) (small : u.emit.width a b c ≤ D*(s))
    (pos : 0 < s) {produce perQuery : ℕ}
    (gen : produce ≤ G*(s)^k) (observe : perQuery ≤ G*(s)^k)
    (large : price D G ≤ s) (depth : k+4 ≤ t) :
    u.charge produce perQuery ≤ (s)^t := by
  apply (u.polynomial small pos gen observe).trans
  apply (Nat.mul_le_mul_right _ large).trans
  rw [← pow_succ']
  exact Nat.pow_le_pow_right pos depth

end ThinMatmul.WordRAM.Named
