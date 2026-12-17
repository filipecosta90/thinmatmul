import RawEncoderShift

/-! The setup budget of a materialized adder is the square of its
query budget. Each bind adds only a linear amount to that query budget.
The cross terms cover the two operand lookups at every transformed node. -/
set_option maxHeartbeats 600000
namespace ThinMatmul.RawPort.Repair.Encoder
open PacketRecovery RecursivePacket RecursivePacket.Compile
variable {I J O P R : Type} {s t p q k L M : ℕ}

def bindAux {I : Type} {p : ℕ} (keep : R → I) (c : Adder O I) (d : Adder P (R ⊕ O))
    (read : ∀ j, Read (keep j) p) (x : Terminal t c) (y : Terminal q d)
    (room : p+t+q+16*(c.cost+d.cost+1) ≤ L) :
    Result (Compile.bind keep c d) L ((c.cost+d.cost+1)*(4*L)) := by
  match c with
  | .finish out =>
    rw [Terminal] at x
    rw [Adder.cost,zero_add] at room
    rw [Compile.bind,Adder.cost,zero_add]
    let r := Sum.elim (some ∘ keep) out
    let f : ∀ j, Read (r j) (p+t+4) := by
      intro j
      cases j with
      | inl i =>
        let z := read i
        exact ⟨(some z.out.1,z.out.2+4),congrArg some z.hit,
          by dsimp only;have := z.fee;omega⟩
      | inr o => exact ((x o).spend 4).widen (by omega)
    exact renumber r d f y (by omega)
  | .step a b c =>
    rw [Terminal] at x
    rw [Adder.cost] at room
    rw [Compile.bind,Adder.cost]
    let f : ∀ j, Read ((some ∘ keep) j) (p+4) := fun j =>
      ⟨(some (read j).out.1,(read j).out.2+4),congrArg some (read j).hit,Nat.add_le_add_right (read j).fee _⟩
    let v := bindAux (some ∘ keep) c d f x y (by omega)
    refine (v.cons a b).bill 8 ?_
    rw [Nat.add_assoc 1 c.cost d.cost,Nat.add_assoc 1 (c.cost+d.cost) 1,
        Nat.add_mul 1 (c.cost+d.cost+1),one_mul]
    omega

structure Engine (c : Adder O I) (p : ℕ) extends Result c p (p*p) where
  low : 8*(c.cost+1) ≤ p

variable {c : Adder O I}

def reprice {I : Type} (c : Adder O I) (x : Terminal p c) (h : p ≤ q) : Terminal q c := by
  match c with
  | .finish f =>
    rw [Terminal] at x ⊢
    exact fun j => (x j).widen h
  | .step i j c =>
    rw [Terminal] at x ⊢
    exact reprice c x h

def Engine.widen (x : Engine c p) (h : p ≤ q) : Engine c q := by
  by_cases e : p = q
  · subst q; exact x
  refine ⟨⟨x.code,x.cash+4*(x.code.cost+1),reprice x.code x.last h,x.hit,?_⟩,
    x.low.trans h⟩
  rw [x.hit]
  have inc : p+1 ≤ q := by omega
  exact Nat.le_trans (Nat.add_le_add x.paid (show 4*(c.cost+1) ≤ p from by have := x.low;omega))
    ((show p*p+p ≤ (p+1)*(p+1) by nlinarith).trans (Nat.mul_le_mul inc inc))

def Engine.emit (f : O → Option I) (z : ∀ j, Read (f j) t) :
    Engine (.finish f) (t+8) :=
  ⟨⟨.finish f,4,by rw [Terminal];exact fun j => (z j).widen (by omega),rfl,
    by nlinarith⟩,by rw [Adder.cost];omega⟩

def Engine.step {c : Adder O (Option I)} (x : Engine c p) (a b : I) :
    Engine (.step a b c) (p+8) :=
  ⟨⟨.step a b x.code,x.cash+8+4*(c.cost+1),by rw [Terminal];exact reprice x.code x.last (by omega),
     congrArg (Adder.step a b) x.hit,by have := x.low;have := x.paid;nlinarith⟩,
    by rw [Adder.cost];have := x.low;omega⟩

theorem total_ledger {a b d L : ℕ} (h : a+b+4*d ≤ L) :
    d*(4*L)+(a*a+b*b) ≤ L*L := by
  have h1 : a+b ≤ L := by omega
  have x := Nat.mul_le_mul_left L h
  have y := Nat.mul_le_mul_right (a+b) h1
  nlinarith

def Engine.redirect {c : Adder O J} (x : Engine c p) (f : J → Option I)
    (read : ∀ j, Read (f j) t) :
    Engine (rebase f c) (p+t+32*(c.cost+1)) := by
  let L := p+t+32*(c.cost+1)
  let u := renumber f x.code read x.last (L:=L) (by rw [x.hit];unfold L;omega)
  have e : rebase f x.code = rebase f c := congrArg _ x.hit
  refine ⟨(u.cast e).bill x.cash ?_,?_⟩
  · rw [x.hit]
    have r := total_ledger (a:=p) (b:=0) (d:=c.cost+1) (L:=L) (by unfold L;omega)
    exact (Nat.add_le_add_left (x.paid.trans (Nat.le_add_right ..)) _).trans r
  · have := rebase_cost f c;omega

def Engine.connect {d : Adder P (R ⊕ O)} (x : Engine c p) (y : Engine d q)
    (keep : R → I) (read : ∀ j, Read (keep j) t) :
    Engine (Compile.bind keep c d) (p+q+t+32*(c.cost+d.cost+1)) := by
  let L := p+q+t+32*(c.cost+d.cost+1)
  let u := bindAux keep x.code y.code read x.last y.last
    (L:=L) (by rw [x.hit,y.hit];unfold L;omega)
  have e : Compile.bind keep x.code y.code = Compile.bind keep c d := by rw [x.hit,y.hit]
  refine ⟨(u.cast e).bill (x.cash+y.cash) ?_,?_⟩
  · rw [x.hit,y.hit]
    have r := total_ledger (a:=p) (b:=q) (d:=c.cost+d.cost+1) (L:=L) (by unfold L;omega)
    exact (Nat.add_le_add_left (Nat.add_le_add x.paid y.paid) _).trans r
  · have := bind_cost keep c d;omega

end ThinMatmul.RawPort.Repair.Encoder
