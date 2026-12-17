import RamWireStorage

/-! A listing is executed from numbered bit records only. Every tap
resolves once against the final memory. The result is an ordered gate
list and a list of encoded key-value pairs, plus the fallback signal
of register zero used by Listing.lower. -/
namespace ThinMatmul.WordRAM.Flat.Physical
open Straight
variable {A B : Type} {u : Port A} {v : Port B} {s : Store} {b n : ℕ}

def tap (v : Port B) (p : B × ℕ) : Cell := (v.put p.1,num p.2)

structure Tape where
  instructions : List Op
  taps : List Cell

def inputTape (u : Port A) (v : Port B) (L : Listing A B) : Tape :=
  ⟨instructions u L,L.taps.map (tap v)⟩

def resolve (s : Store) : List Cell → List Cell × ℕ
  | [] => ([],0)
  | (k,j)::l =>
    let z := s.read j
    let r := resolve s l
    ((k,z.1)::r.1,r.2+z.2+8*(k.length+z.1.length+1))

theorem resolve_ok (s : Store) (l : List Cell) :
    (resolve s l).1 = l.map (fun p => (p.1,(s.read p.2).1)) := by
  induction l with
  | nil => rfl
  | cons p l ih => rw [resolve,List.map_cons];simp only [ih]

theorem resolve_bound (l : List Cell) (h : s.Well b n) (xs : Small l b) :
    Small (resolve s l).1 b ∧
      (resolve s l).2 ≤ l.length*(160*(b+1)*(n+1)) := by
  induction l with
  | nil => exact ⟨by simp [Small,resolve],Nat.zero_le _⟩
  | cons p l ih =>
    obtain ⟨k,j⟩ := p
    have f : k.length ≤ b ∧ j.length ≤ b := xs (k,j) List.mem_cons_self
    obtain ⟨small,cost⟩ := h.load f.2
    obtain ⟨a,t⟩ := ih fun _ m => xs _ (List.mem_cons_of_mem _ m)
    rw [resolve,List.length_cons,Nat.succ_mul l.length]
    refine ⟨small_cons a f.1 small,?_⟩
    dsimp only
    rw [add_assoc]
    apply Nat.add_le_add t
    nlinarith only [cost,small,f.1,Nat.le_mul_of_pos_right (b+1) (Nat.succ_pos n),Nat.zero_le b]

theorem resolve_fetch [DecidableEq B] (v : Port B) (s : Store) (x : B)
    (l : List (B × ℕ)) :
    (fetch (v.put x) (s.read []).1 (resolve s (l.map (tap v))).1).1 =
      (s.read (num (address x l))).1 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨k,j⟩
    simp only [List.map_cons,tap,resolve,fetch_eq,address,v.inj.eq_iff]
    split
    · rfl
    · exact ih

structure Table where
  lines : List Line
  cells : List Cell
  fallback : Bits
  visits : ℕ

def lineBits (t : Line) : ℕ := 8*(t.2.1.length+t.2.2.length+2)

def Tape.compile (p : Tape) : Table :=
  let s := p.instructions.foldl Store.run Store.empty
  let out := resolve s p.taps
  let base := s.read []
  ⟨s.stack.reverse,out.1,base.1,s.cost+out.2+base.2+(s.stack.map lineBits).sum+8⟩

def table (u : Port A) (v : Port B) (L : Listing A B) :=
  (inputTape u v L).compile

namespace Table

def query (t : Table) (u : Port A) (v : Port B) (x : B) : Wire A × ℕ :=
  let q := fetch (v.put x) t.fallback t.cells
  (u.wire q.1,v.write x+8*q.2+u.wireRead q.1+4)

def decode (t : Table) (u : Port A) (v : Port B) : Straight.Add A B :=
  ⟨t.lines.map u.gate,fun x => (t.query u v x).1⟩

def setup (t : Table) (u : Port A) := t.visits + (t.lines.map u.gateRead).sum

end Table

theorem lines_ok (u : Port A) (v : Port B) (L : Listing A B) :
    (table u v L).lines = L.finalState.gates.map u.line := by
  change (execute u L).stack.reverse = _
  rw [(execute_ok u L).2.1,List.reverse_reverse]

theorem output_ok [DecidableEq B] (u : Port A) (v : Port B) (L : Listing A B) (x : B) :
    (fetch (v.put x) (table u v L).fallback (table u v L).cells).1 =
      u.signal (L.lower.out x) :=
  (resolve_fetch v (execute u L) x L.taps).trans ((execute_ok u L).2.2 _)

theorem decoded [DecidableEq B] (u : Port A) (v : Port B) (L : Listing A B) :
    (table u v L).decode u v = L.lower := by
  simp only [Table.decode,Table.query,output_ok,Port.wire_ok,lines_ok,List.map_map]
  have links : u.gate ∘ u.line = id := funext u.gate_ok
  rw [links,List.map_id]
  rfl

theorem decoded_network [DecidableEq B] (u : Port A) (v : Port B)
    (P : Transpose.Network Int A B) :
    (table u v (freeze P)).decode u v = Emit.lower P := by rw [decoded,frozen]

end ThinMatmul.WordRAM.Flat.Physical
