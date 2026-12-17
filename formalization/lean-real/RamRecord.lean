import RamLastComputed

/-! A template tape uses five length words followed by triples, in the
order X, Y, products, Z, outputs. A zero wire has tag zero. Positive odd
numbers address the input list and positive even numbers the gate list.
The reader scans the tape once and never consults the label type. -/
namespace ThinMatmul.WordRAM
namespace Tape

abbrev Triple := ℕ × ℕ × ℕ

def wire : Port → ℕ
  | none => 0
  | some (.inl i) => 2*i+1
  | some (.inr j) => 2*j+2

def readWire (k : ℕ) : Port :=
  if k = 0 then none else
    if k % 2 = 1 then some (.inl (k / 2)) else some (.inr (k / 2 - 1))

@[simp] theorem read_wire (i : Port) : readWire (wire i) = i := by
  rcases i with _ | (i|j)
  · rfl
  · simp only [readWire,wire,ite_eq_right (by omega : ¬2*i+1=0),
      ite_eq_left (by omega : (2*i+1)%2=1),show (2*i+1)/2=i by omega]
  · simp only [readWire,wire,ite_eq_right (by omega : ¬2*j+2=0),
      ite_eq_right (by omega : ¬(2*j+2)%2=1),show (2*j+2)/2-1=j by omega]

def gate (g : Line) : Triple := (g.1.toNat, wire g.2.1, wire g.2.2)
def prod (g : Port × Port) : Triple := (0, wire g.1, wire g.2)
def output (i : Port) : Triple := (0,wire i,0)

def readGate (t : Triple) : Line := (t.1 == 1,readWire t.2.1,readWire t.2.2)
def readProd (t : Triple) := (readWire t.2.1,readWire t.2.2)
def readOutput (t : Triple) := readWire t.2.1

theorem gate_id (g : Line) : readGate (gate g) = g := by
  rcases g with ⟨b,x,y⟩
  cases b <;> simp [gate,readGate]
theorem prod_id (g : Port × Port) : readProd (prod g) = g := by simp [prod,readProd]
theorem out_id (g : Port) : readOutput (output g) = g := by simp [output,readOutput]

variable {I : Type}

def put (f : I → Triple) (xs : List I) : List ℕ :=
  xs.flatMap (fun x => let t := f x; [t.1,t.2.1,t.2.2])

def take (f : Triple → I) : ℕ → List ℕ → List I × List ℕ
  | 0, tape => ([],tape)
  | n+1, a::b::c::tape =>
    let r := take f n tape
    (f (a,b,c)::r.1, r.2)
  | _+1, _ => ([],[])

theorem length_put (f : I → Triple) (xs : List I) :
    (put f xs).length = 3*xs.length := by
  induction xs with
  | nil => simp [put]
  | cons x xs ih =>
    change ([_ ,_ ,_ ] ++ put f xs).length = _
    rw [List.length_append,ih,List.length_cons]
    simp
    omega

theorem roundtrip (f : I → Triple) (g : Triple → I) (good : ∀ x, g (f x) = x)
    (xs : List I) (ys : List ℕ) :
    take g xs.length (put f xs ++ ys) = (xs,ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change take g (xs.length+1) ((f x).1 :: (f x).2.1 :: (f x).2.2 :: (put f xs ++ ys)) = _
    rw [take,ih,Prod.mk.eta,good]

def write (p : Program) : List ℕ :=
  p.X.length :: p.Y.length :: p.middle.length :: p.Z.length :: p.send.length ::
  (put gate p.X ++ (put gate p.Y ++ (put prod p.middle ++
    (put gate p.Z ++ (put output p.send ++ [])))))

def read : List ℕ → Option Program
  | u::v::w::y::z::t =>
    let r := take readGate u t
    let s := take readGate v r.2
    let a := take readProd w s.2
    let b := take readGate y a.2
    let c := take readOutput z b.2
    some ⟨r.1,s.1,a.1,b.1,c.1⟩
  | _ => none

theorem exact_read (p : Program) : read (write p) = some p := by
  simp only [read,write,roundtrip gate readGate gate_id,roundtrip prod readProd prod_id,
    roundtrip output readOutput out_id]

theorem size (p : Program) : (write p).length = 5 + 3*(p.work + p.send.length) := by
  simp only [write,List.length_cons,List.length_append,length_put,List.length_nil,Program.work]
  omega



variable {a b c m n k : ℕ}

theorem wire_bound (i : Port) (ok : InBounds m n i) (x : m ≤ k) (y : n ≤ k) :
    wire i ≤ 2*k := by
  rcases i with _ | (i|j) <;> simp only [wire,InBounds] at * <;> omega

theorem put_bound (f : I → Triple) (xs : List I)
    (good : ∀ x ∈ xs, (f x).1 ≤ n ∧ (f x).2.1 ≤ n ∧ (f x).2.2 ≤ n) :
    ∀ z ∈ put f xs, z ≤ n := by
  intro z hz
  obtain ⟨x,hx,case⟩ := List.mem_flatMap.mp hz
  obtain ⟨u,v,w⟩ := good x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at case
  rcases case with rfl|rfl|rfl <;> assumption

theorem source_bound (xs : List Line) (fit : SourceFits m xs) (x : m ≤ k)
    (y : xs.length ≤ k) : ∀ z ∈ put gate xs, z ≤ 2*k+1 := by
  apply put_bound
  intro i hi
  obtain ⟨l,r⟩ := fit i hi
  have a := wire_bound _ l x y
  have b := wire_bound _ r x y
  unfold gate
  cases i.1 <;> simp [Bool.toNat] <;> omega

theorem word_bound (p : Program) (fit : p.Fits a b c) (small : p.width a b c ≤ k) :
    ∀ z ∈ write p, z ≤ 2*k + 1 := by
  obtain ⟨u,v,w,prodOK,outOK,last⟩ := fit
  simp only [Program.width,area,max_le_iff,Program.work] at small
  have up := source_bound p.X u (k:=k) (by omega) (by omega)
  have vp := source_bound p.Y v (k:=k) (by omega) (by omega)
  have wp := source_bound p.Z w (k:=k) (by omega) (by omega)
  have mp : ∀ z ∈ put prod p.middle, z ≤ 2*k+1 := by
    apply put_bound
    intro i hi
    obtain ⟨l,r⟩ := prodOK i hi
    exact ⟨Nat.zero_le _,Nat.le_succ_of_le (wire_bound _ l (by omega) (by omega)),
      Nat.le_succ_of_le (wire_bound _ r (by omega) (by omega))⟩
  have op : ∀ z ∈ put output p.send, z ≤ 2*k+1 := by
    apply put_bound
    intro i hi
    exact ⟨Nat.zero_le _,Nat.le_succ_of_le
      (wire_bound _ (outOK i hi) (by omega) (by omega)),Nat.zero_le _⟩
  intro z hz
  simp only [write,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hz
  rcases hz with h|h|h|h|h|h|h|h|h|h
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact up _ h
  · exact vp _ h
  · exact mp _ h
  · exact wp _ h
  · exact op _ h

theorem words (p : Program) (fit : p.Fits a b c) (small : p.width a b c ≤ k) :
    (write p).length ≤ 5+6*k := by
  have := fit.2.2.2.2.2
  simp only [Program.width,area,max_le_iff] at small
  rw [size];omega

end Tape
end ThinMatmul.WordRAM
