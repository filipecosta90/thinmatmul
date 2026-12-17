import RamWireCost

/-! Serialize a whole listing to one bit stream. Every field is
terminated and every record has a leading presence bit. Parsing
counts the bits it actually consumes, stopping at the end of a
listing even when more data follow it. -/
namespace ThinMatmul.WordRAM.Flat.Physical.Stream

def field : Bits → Bits
  | [] => [false]
  | x::l => true::x::field l

def parseField : Bits → Bits × Bits × ℕ
  | [] => ([],[],0)
  | [true] => ([],[],1)
  | false::l => ([],l,1)
  | true::x::l =>
    let p := parseField l
    (x::p.1,p.2.1,2+p.2.2)

theorem field_size (x : Bits) : (field x).length = 2*x.length+1 := by
  induction x <;> simp only [field,List.length_cons,List.length_nil, *];omega

theorem field_ok (x r : Bits) :
    parseField (field x ++ r) = (x,r,(field x).length) := by
  induction x with
  | nil => rfl
  | cons i x ih =>
    simp only [field,List.cons_append,parseField,ih,List.length_cons]
    rw [Nat.add_comm 2]

def pair (x : Cell) : Bits := field x.1 ++ field x.2

def parsePair (l : Bits) : Cell × Bits × ℕ :=
  let a := parseField l
  let b := parseField a.2.1
  ((a.1,b.1),b.2.1,a.2.2+b.2.2)

theorem pair_ok (x : Cell) (r : Bits) :
    parsePair (pair x ++ r) = (x,r,(pair x).length) := by
  simp only [parsePair,pair,List.append_assoc,field_ok,List.length_append]

def item : Op → Bits
  | .idle => false::false::false::pair ([],[])
  | .kill i => false::false::true::pair (i,[])
  | .load i x => false::true::false::pair (i,x)
  | .combine m i j => true::m::false::pair (i,j)

def parseItem : Bits → Op × Bits × ℕ
  | a::b::c::l =>
    let t := parsePair l
    let op := if a then Op.combine b t.1.1 t.1.2 else
      if b then Op.load t.1.1 t.1.2 else if c then Op.kill t.1.1 else Op.idle
    (op,t.2.1,t.2.2+3)
  | _ => (.idle,[],0)

theorem item_ok (x : Op) (r : Bits) :
    parseItem (item x ++ r) = (x,r,(item x).length) := by
  cases x <;> simp only [item,List.cons_append,parseItem,pair_ok,List.length_cons] <;> rfl

structure Format (A : Type) where
  put : A → Bits
  read : Bits → A × Bits × ℕ
  cancel : ∀ x r, read (put x ++ r) = (x,r,(put x).length)

namespace Format

variable {A : Type} (f : Format A)

def emit : List A → Bits
  | [] => [false]
  | x::l => true::(f.put x ++ emit l)

def readMany : ℕ → Bits → List A × Bits × ℕ
  | 0,l => ([],l,0)
  | _+1,[] => ([],[],0)
  | _+1,false::l => ([],l,1)
  | n+1,true::l =>
    let x := f.read l
    let r := readMany n x.2.1
    (x.1::r.1,r.2.1,x.2.2+r.2.2+1)

theorem cancel_many (l : List A) (r : Bits) (n : ℕ) (room : (f.emit l).length ≤ n) :
    f.readMany n (f.emit l ++ r) = (l,r,(f.emit l).length) := by
  induction l generalizing n with
  | nil =>
    cases n
    · simp [emit] at room
    · rfl
  | cons x l ih =>
    simp only [emit,List.length_cons,List.length_append] at room
    cases n with
    | zero => omega
    | succ n =>
      simp only [emit,List.cons_append,List.append_assoc,readMany,f.cancel,List.length_cons,
        List.length_append,ih n (by omega)]

theorem upper (l : List A) (m : ℕ) (h : ∀ x ∈ l, (f.put x).length ≤ m) :
    (f.emit l).length ≤ l.length*(m+1)+1 := by
  induction l with
  | nil => simp [emit]
  | cons x l ih =>
    simp only [emit,List.length_cons,List.length_append,add_mul,one_mul]
    have s := ih (fun y p => h y (List.mem_cons_of_mem _ p))
    have t := h x List.mem_cons_self
    omega

end Format

def ops : Format Op := ⟨item,parseItem,item_ok⟩
def cells : Format Cell := ⟨pair,parsePair,pair_ok⟩

def dump (p : Tape) := ops.emit p.instructions ++ cells.emit p.taps

def unpack (n : ℕ) (l : Bits) : Tape × Bits × ℕ :=
  let a := ops.readMany n l
  let b := cells.readMany n a.2.1
  (⟨a.1,b.1⟩,b.2.1,a.2.2+b.2.2)

theorem unpack_ok (t : Tape) (r : Bits) (n : ℕ) (room : (dump t).length ≤ n) :
    unpack n (dump t ++ r) = (t,r,(dump t).length) := by
  rw [dump,List.length_append] at room
  simp only [unpack,dump,List.append_assoc,List.length_append,
    ops.cancel_many t.instructions _ n (by omega),
    cells.cancel_many t.taps _ n (by omega)]

def read (s : Bits) := unpack s.length s

theorem read_ok (p : Tape) : read (dump p) = (p,[],(dump p).length) := by
  simpa only [List.append_nil,read] using unpack_ok p [] (dump p).length le_rfl

end ThinMatmul.WordRAM.Flat.Physical.Stream

namespace ThinMatmul.WordRAM.Flat.Physical
variable {A B : Type} {b : ℕ} {u : Port A} {v : Port B} {L : Listing A B}

theorem Room.stream_size (h : Room u v L b) :
    (Stream.dump (inputTape u v L)).length ≤ 8*(b+1)^2 := by
  open ThinMatmul.WordRAM.Flat.Physical.Stream in
  have a := ops.upper (instructions u L) (4*b+5) (by
    intro x m
    have f : Fits b x := by
      rcases List.mem_append.mp m with p|p
      · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp p
        exact ⟨by rw [num_size];exact (h.addresses.1 z hz).le,
          (Nat.succ_le_succ (u.fit _)).trans h.labels.1⟩
      · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp p
        exact commands_fit z (h.addresses.2.1 z hz)
    cases x <;> simp only [ops,item,pair,List.length_append,List.length_cons,
      field_size,List.length_nil,Fits] at * <;> omega)
  open ThinMatmul.WordRAM.Flat.Physical.Stream in
  have c := cells.upper (L.taps.map (tap v)) (4*b+5) (by
    intro x m
    have p := h.small x m
    simp only [cells,pair,List.length_append,field_size]
    omega)
  apply (List.length_append.le.trans (Nat.add_le_add a c)).trans
  rw [← add_assoc,add_right_comm _ 1,←add_mul]
  simp only [instructions,List.length_append,List.length_map]
  have := h.length
  unfold Listing.size at this
  nlinarith

end ThinMatmul.WordRAM.Flat.Physical

namespace ThinMatmul.WordRAM.Flat.Physical

/-- Two sequential phases. A read consumes one stream, followed by
an interpreter pass on its records. Charge 64 visits per consumed
or emitted bit to include copying, append, list markers, reversal,
and a preliminary length scan for parser fuel. -/
def assemble (bits : Bits) : Table × ℕ :=
  let x := Stream.read bits
  (x.1.compile,64*(bits.length+x.2.2))

variable {A B : Type} (u : Port A) (v : Port B) (L : Listing A B)

def listingBits := Stream.dump (inputTape u v L)
def parsed := (assemble (listingBits u v L)).1

theorem parsed_eq : parsed u v L = table u v L := by
  simp only [parsed,listingBits,assemble,Stream.read_ok];rfl

def materialize := (parsed u v L).decode u v

theorem materialize_eq [DecidableEq B] : materialize u v L = L.lower := by
  rw [materialize,parsed_eq,decoded]

def prepare :=
  (L.inputs.map fun x => u.write x.1).sum +
  (L.taps.map fun y => v.write y.1).sum +
  (assemble (listingBits u v L)).2 + (parsed u v L).setup u

theorem prepare_le {b : ℕ} (h : Room u v L b) : prepare u v L ≤ 4096*(b+1)^3 := by
  have a := sumBound L.inputs (fun x => u.write x.1) b
    (fun x _ => (u.write_le _).trans h.fees.1)
  have c := sumBound L.taps (fun x => v.write x.1) b
    (fun x _ => (v.write_le _).trans h.fees.2)
  have t : (L.inputs.map (fun x => u.write x.1)).sum +
      (L.taps.map (fun x => v.write x.1)).sum ≤ b*b := by
    apply (Nat.add_le_add a c).trans
    rw [←add_mul]
    apply Nat.mul_le_mul_right
    have := h.length
    unfold Listing.size at this
    omega
  simp only [prepare,parsed_eq,assemble,listingBits,Stream.read_ok]
  nlinarith only [t,h.stream_size,h.setup_bound,Nat.zero_le b,Nat.zero_le (b^2),Nat.zero_le (b^3)]

end ThinMatmul.WordRAM.Flat.Physical
