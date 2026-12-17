import RamWireBits

/-! A signal is the empty string for zero, or a tag prefixed to an
input label or a gate number. Registers and output tables both use
lists of address-value records. New writes shadow older records,
including writes of the empty string by a clear instruction. -/
namespace ThinMatmul.WordRAM.Flat.Physical
open Straight

abbrev Cell := Bits × Bits
abbrev Line := Bool × Bits × Bits

namespace Port
variable {A : Type} (u : Port A)

def signal : Wire A → Bits
  | none => []
  | some (.inl x) => false::u.put x
  | some (.inr j) => true::num j

def wire : Bits → Wire A
  | [] => none
  | false::l => (u.get l).map fun p => .inl p.1
  | true::l => some (.inr l.length)

def wireRead : Bits → ℕ
  | [] => 2
  | false::l => 2+u.read l
  | true::l => 2+4*l.length

theorem wire_ok (w : Wire A) : u.wire (u.signal w) = w := by
  rcases w with _|(x|i) <;> simp [signal,wire,u.get_put]

theorem signal_budget (w : Wire A) :
    u.wireRead (u.signal w) ≤ 2 + u.price + 4*(u.signal w).length := by
  rcases w with _|(x|i)
  · simp [signal,wireRead]
  · have h := u.read_le x []
    rw [List.append_nil] at h
    simp only [signal,wireRead]
    omega
  · simp only [signal,wireRead,List.length_cons];omega

def line (t : Gate A) : Line := (t.1,u.signal t.2.1,u.signal t.2.2)
def gate (t : Line) : Gate A := (t.1,u.wire t.2.1,u.wire t.2.2)
def gateRead (t : Line) := 2+u.wireRead t.2.1+u.wireRead t.2.2

theorem gate_ok (g : Gate A) : u.gate (u.line g) = g := by simp only [line,gate,wire_ok]

end Port

/-- Read the first matching address. Each candidate includes a full
scan over the record, so skipping a long value is charged even when
the address comparison stops on its first bit. -/
def fetch (key z : Bits) : List Cell → Bits × ℕ
  | [] => (z,2+2*z.length)
  | (a,v)::l =>
    let q := compare key a
    let w := q.2 + 4*(a.length+v.length+1)
    if q.1 then (v,w) else let t := fetch key z l; (t.1,w+t.2)

def Small (l : List Cell) (b : ℕ) :=
  ∀ c ∈ l, c.1.length ≤ b ∧ c.2.length ≤ b

theorem fetch_eq (k z a v : Bits) (l : List Cell) :
    (fetch k z ((a,v)::l)).1 = if k=a then v else (fetch k z l).1 := by
  simp only [fetch,(compare_spec k a).1]
  split <;> rfl

theorem fetch_ok {l : List Cell} {b : ℕ} (small : Small l b) (k z : Bits)
    (hz : z.length ≤ b) :
    (fetch k z l).1.length ≤ b ∧
    (fetch k z l).2 ≤ 16*(b+1)*(l.length+1) := by
  induction l with
  | nil =>
    simp only [fetch,List.length_nil,zero_add,mul_one]
    omega
  | cons c l ih =>
    obtain ⟨a,v⟩ := c
    obtain ⟨h,t⟩ := small (a,v) List.mem_cons_self
    change a.length ≤ b at h
    change v.length ≤ b at t
    obtain ⟨s,r⟩ := ih fun d m => small d (List.mem_cons_of_mem _ m)
    have f := (compare_spec k a).2
    have pos := Nat.zero_le (16*(b+1)*(l.length+1))
    rw [fetch,List.length_cons,mul_add (16*(b+1)) (l.length+1),mul_one]
    split <;> simp only <;> omega

theorem small_cons {l : List Cell} {b : ℕ} (s : Small l b) {k v : Bits}
    (hk : k.length ≤ b) (hv : v.length ≤ b) : Small ((k,v)::l) b := by
  intro c h
  rcases List.mem_cons.mp h with rfl|h
  · exact ⟨hk,hv⟩
  · exact s _ h

end ThinMatmul.WordRAM.Flat.Physical
